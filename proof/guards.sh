#!/usr/bin/env bash
# Checks that each guard of the tracer is paired with what shows it is needed
# (roadmap step 5, mpyw/zerologlintctx#404). It reads the files as text, so
# it runs before lake build, and fails when:
#
# * a field of Guards (Tracer.lean) has no theorem in Guards.lean that turns
#   it off ({ Guards.real with <field> := ... }) and concludes that the tracer
#   is then Unsound or raises a FalseAlarm;
# * a FalseAlarm theorem's world has no theorem <world>.Defines <r>. Without
#   it, AllFine could hold because no run ever gets to the terminator;
# * such a theorem is not named in the guard table of INVARIANTS.md;
# * a guard table of INVARIANTS.md names a mutant that mutants/ does not have,
#   or has a row with no mutant;
# * a mutant that seeds a bug in the tracer is not named in INVARIANTS.md,
#   so the guard it removes has no row.

set -euo pipefail
cd "$(dirname "$0")"

perl -e '
use strict;
use warnings;
use File::Find;

sub slurp { local $/; open my $f, "<", $_[0] or die "$_[0]: $!"; my $s = <$f>; close $f; $s }

my $status = 0;
sub fail { print STDERR "guards.sh: $_[0]\n"; $status = 1 }

# The fields of Guards: the indented "name :" lines of the structure.
my @fields;
my $in = 0;
for (split /\n/, slurp("ZerologLintCtx/Tracer.lean")) {
    if (/^structure Guards where/) { $in = 1; next }
    next unless $in;
    last if /^\S/;
    push @fields, $1 if /^  (\w+) :/;
}
fail("found no field of Guards in Tracer.lean") unless @fields;

# Each theorem of Guards.lean, with its statement: what follows its name up
# to the first := outside braces and parentheses.
my $guards = slurp("ZerologLintCtx/Guards.lean");
my (%stmt, @order);
while ($guards =~ /^theorem (\S+)/mg) {
    my ($name, $i, $depth, $s) = ($1, pos($guards), 0, "");
    while ($i < length $guards) {
        my $c = substr($guards, $i, 1);
        last if $depth == 0 && substr($guards, $i, 2) eq ":=";
        $depth++ if $c =~ /[({\[]/;
        $depth-- if $c =~ /[)}\]]/;
        $s .= $c;
        $i++;
    }
    ($stmt{$name} = $s) =~ s/\s+/ /g;
    push @order, $name;
}

my (%byField, %defines, @needed);
for my $name (@order) {
    my $s = $stmt{$name};
    $defines{"$1 $2"} = 1 if $s =~ /^\s*:\s*(\w+)\.Defines (\d+)\s*$/;
    next unless $s =~ /\{ Guards\.real with (\w+) :=/;
    my $field = $1;
    unless ($s =~ /\)\.(Unsound|FalseAlarm) (\w+) (\d+)/) {
        fail("$name turns off $field, but concludes neither Unsound nor FalseAlarm");
        next;
    }
    push @{$byField{$field}}, $name;
    push @needed, [$name, $1, $2, $3];
}
for my $f (@fields) {
    fail("the guard $f has no theorem in Guards.lean that shows the tracer without it is wrong")
        unless $byField{$f};
}
for (@needed) {
    my ($name, $kind, $world, $r) = @$_;
    fail("$name is a FalseAlarm on $world, and no theorem says $world.Defines $r")
        if $kind eq "FalseAlarm" && !$defines{"$world $r"};
}

# The mutants by name, the first line of each patch, with the files each seeds
# its bug in.
my %mutant;
find(sub {
    return unless /\.patch\z/;
    my $patch = slurp($_);
    my ($name) = $patch =~ /\A(\S[^\n]*)\n\n/;
    my @files = $patch =~ m{^diff --git a/\S+ b/(\S+)$}mg;
    unless (defined $name && @files) {
        fail("$File::Find::name has no name or no diff");
        return;
    }
    fail("two mutants have the name \"$name\"") if $mutant{$name};
    $mutant{$name} = \@files;
}, "../mutants");
fail("found no mutant in mutants/") unless %mutant;

my $inv = slurp("INVARIANTS.md");
my ($section) = $inv =~ /^### Each guard of the tracer is needed[^\n]*\n(.*?)^#/ms;
fail("INVARIANTS.md has no section \"Each guard of the tracer is needed\"") unless defined $section;
for (@needed) {
    my $name = $_->[0];
    fail("$name is not in the guard table of INVARIANTS.md")
        if defined $section && index($section, "`$name`") < 0;
}

# Each table whose last column is Mutant: every row names a mutant that
# mutants/ has, or says it shares the one above.
my @lines = split /\n/, $inv;
for (my $i = 0; $i + 1 < @lines; $i++) {
    next unless $lines[$i] =~ /\|\s*Mutant\s*\|\s*$/ && $lines[$i + 1] =~ /^\|\s*---/;
    for (my $j = $i + 2; $j < @lines && $lines[$j] =~ /^\|/; $j++) {
        my @cells = split /(?<!\\)\|/, $lines[$j];
        my $last = $cells[-1] =~ /\S/ ? $cells[-1] : $cells[-2];
        my @named = $last =~ /"([^"]+)"/g;
        fail("INVARIANTS.md:" . ($j + 1) . " names no mutant") unless @named || $last =~ /the mutant above/;
        for my $c (@named) {
            fail("INVARIANTS.md:" . ($j + 1) . " names \"$c\", which mutants/ does not have")
                unless exists $mutant{$c};
        }
    }
}

# A mutant of the tracer removes a guard, so INVARIANTS.md must name it.
(my $flat = $inv) =~ s/\s+/ /g;
my $tracer = qr{^(internal/chain/(tracing|memo|event|callee)\.go|internal/ssaflow/|proof/Main\.lean|proof/ZerologLintCtx/Tracer\.lean)};
my @ofTracer = grep { grep { $_ =~ $tracer } @{$mutant{$_}} } sort keys %mutant;
for my $c (@ofTracer) {
    fail("the mutant \"$c\" (@{$mutant{$c}}) is not named in INVARIANTS.md")
        if index($flat, "\"$c\"") < 0;
}

printf "guards.sh: %d guards, %d theorems that show one is needed, %d mutants of the tracer\n",
    scalar @fields, scalar @needed, scalar @ofTracer
    if $status == 0;
exit $status;
'
