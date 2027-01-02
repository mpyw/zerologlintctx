# Architecture

This document describes the internal architecture of zerologlintctx.

## Overview

zerologlintctx uses SSA (Static Single Assignment) form analysis to track zerolog chains and detect missing context propagation. The analyzer is built on the [`go/analysis`](https://pkg.go.dev/golang.org/x/tools/go/analysis) framework.

```
zerologlintctx/
├── cmd/zerologlintctx/        # CLI entry point (singlechecker)
├── plugin/                    # golangci-lint module plugin
├── internal/                  # Core analysis logic
│   ├── chain/                 # zerolog semantics: the tracer and the checker
│   │   ├── checker.go         # Checker: checks each call, go and defer
│   │   ├── callee.go          # Classifies the function a call runs by zerologapi
│   │   ├── context.go         # Which functions have a context in scope, fresh contexts
│   │   ├── tracing.go         # Trace states, value tracing
│   │   ├── event.go           # Which event a value is, and Event.Ctx in place
│   │   ├── verdict.go         # Yes, no or neutral, and how they combine
│   │   └── memo.go            # The verdict of each value, and the traces in progress
│   ├── ssaflow/               # Where a value comes from; knows nothing of zerolog
│   │   ├── doc.go             # Package documentation
│   │   ├── resolve.go         # Resolver: what a read can see, one source at a time
│   │   ├── store.go           # The stores that reach a read
│   │   ├── closure.go         # Index of closures and func literals
│   │   ├── callee.go          # The declared function a call runs, and its receiver
│   │   ├── match.go           # Whether two addresses are the same
│   │   ├── place.go           # An address as a root and its selections
│   │   ├── walk.go            # Walks the paths of the control flow
│   │   ├── live.go            # The blocks and edges a branch on a constant leaves
│   │   ├── model.go           # Model: what a library does with memory
│   │   └── value.go           # SSA plumbing the other files stand on
│   ├── directive/             # Comment directive handling
│   │   └── ignore.go          # //zerologlintctx:ignore parsing, directive problems
│   └── zerologapi/            # What each zerolog function and method does
│       └── zerologapi.go      # Classify, the exceptions, context types, Model
├── testdata/src/              # Test fixtures and library stubs
├── analyzer.go                # Public analyzer, directive reporting
└── analyzer_test.go           # Integration tests
```

### Packages

| Package | Knows | Imports |
|---------|-------|---------|
| `internal/zerologapi` | The zerolog API: what each function and method does, and what zerolog does with memory (`Model`) | Nothing of this module |
| `internal/ssaflow` | Where a value of a function in SSA form comes from: places, stores, closures, walks of the control flow | Nothing of this module |
| `internal/chain` | When a chain or a Logger has context: the tracer, the checker, `Event.Ctx` in place, fresh contexts | `ssaflow`, `zerologapi` |
| `internal/directive` | The `//zerologlintctx:` comments | Nothing of this module |

`ssaflow` does not import `zerologapi`, and no code in it names zerolog. What
it must know of a library, it asks a `Model` (see
[The Library Model](#the-library-model)). `chain` passes it
`zerologapi.Model`.

## Detection Logic

### What Gets Detected

| Pattern | Condition | Message |
|---------|-----------|---------|
| Event chain missing `.Ctx()` | `KindTerminator`: a method of Event that returns nothing | `zerolog call chain missing .Ctx(<name>)` |
| Direct logging on Logger without context | `KindDirectLog` on a Logger, and the Logger has no context | `zerolog direct logging bypasses context; use Event chain with .Ctx(<name>)` |
| Direct logging via log package | `KindDirectLog` on a function of `zerolog/log` | `zerolog direct logging bypasses context; use Event chain with .Ctx(<name>)` |

`<name>` is the first usable `context.Context` parameter, such as `ctx` or
`c`, or `*name` for a `*context.Context` one, such as `*pc`. A parameter whose type is a type parameter
counts when the constraint is, or embeds, `context.Context`, as for
`func f[C context.Context](ctx C)`. A closure without one of its own takes the name
from the function it is declared in. Where that name means something else at
the call, such as a parameter of the closure or a local variable that shadows
it, the context cannot be passed there, and nothing is reported.

Every call is checked the same way, whether it is a plain call, a `go`
statement or a `defer` statement. `ssaflow.CalleeOf` resolves the declared
function a call runs, and its receiver, in each of the three forms a method
can take, and `calleeOf` in `internal/chain/callee.go` classifies it with
`zerologapi.Classify`:

| Form | SSA | Receiver |
|------|-----|----------|
| `e.Msg("x")` | `(*Event).Msg(e, "x")` | `Args[0]` |
| `m := e.Msg; m("x")` | `(*Event).Msg$bound(e)`, then a call to it | `Bindings[0]` |
| `f := (*Event).Msg; f(e, "x")` | `(*Event).Msg$thunk(e, "x")` | `Args[0]` |

Tracing resolves each call in the chain the same way, so `info := l.Info;
info()` is traced back to `l`.

A closure that captures `info` loads it from the variable, and calls what it
loads. `Closures.CalleeOf` takes the one value stored to the variable as the
callee, and a method value's receiver is then what the method value is bound
to, in the function that makes the closure. It is read where the closure runs:
its only call, `go` or `defer` statement, or else the `MakeClosure`. The same
goes for the struct a method expression of a promoted method is passed, when
the closure loads it from a variable it captures. A method expression takes its
receiver from the call, so `msg := (*zerolog.Event).Msg; func() { msg(e, "x")
}()` is traced to `e`. A `Ctx` call in place counts both in the closure, before
the terminator, and in the function that makes the closure, before it runs.

A method expression of a method promoted through an embedded field, such as
`myEvent.Msg(me, "x")` for `type myEvent struct{ *zerolog.Event }`, passes
the struct in `Args[0]`. `CalleeOf` records the embedded fields that lead to
the receiver, and tracing reads it from the stores to those fields. An
embedded pointer partway, as in `type outer struct{ *myEvent }`, is followed
to each struct that can be stored there. A plain call or method value of the
same promoted method reads the event past a load of the pointer, which is
followed in the same way (see [Pointers Read From Memory](#pointers-read-from-memory)). A `Ctx` call in place on the
embedded event, such as `me.Ctx(ctx)` with its result unused, counts as it
does for an event in memory, through an embedded pointer partway too.

A conversion between types with the same underlying type, such as
`zerolog.Logger(d)` for `type definedLogger zerolog.Logger`, keeps the value,
and tracing goes on through it.

### The zerolog API

`zerologapi.Classify` tells what a zerolog function or method does. The tracer
and the checker ask it, and match no names of their own. It returns a
`Method`:

| Field | Meaning |
|-------|---------|
| `Kind` | What a call does (see below) |
| `Recv` | The zerolog type of the receiver: Event, Logger, Context, or none |
| `Result` | The zerolog type of the only result, or none |
| `Keeps` | The sources of the receiver's context that the result still has |
| `SameAsRecv` | The result is the receiver itself, not a value made from it |
| `Source` | The context a `KindSource` sets |

Most of it comes from the signature:

| Kind | Rule | Examples |
|------|------|----------|
| `KindTerminator` | A method of Event that returns nothing | `Msg`, `Msgf`, `MsgFunc`, `Send` |
| `KindDirectLog` | A `Print*` method of Logger, or function of `zerolog/log`, that returns nothing, and `Logger.Write` | `Print`, `Printf`, `Println`, `Write` |
| `KindChain` | A method that returns its receiver's type | `Event.Str`, `Context.Str`, `Logger.Level` |
| `KindHandoff` | A method that returns another zerolog type | `Logger.Info`, `Logger.With`, `Context.Logger` |
| `KindOther` | Anything else: a function, or a method that returns another type | `zerolog.New`, `log.Info`, `Logger.GetLevel` |

A method of Event that returns an event returns its receiver, but
`CreateDict` and `Discard` (below). The methods of Logger and Context have a
value receiver, and return a copy.

`zerologapi.Model` tells `ssaflow` what zerolog does with memory (see
[The Library Model](#the-library-model)).

A small table of exceptions holds what zerolog's source, not the signature,
tells. Each row cites zerolog v1.35.1, and `zerologapi_test.go` tests each:

| Function or method | Kind | Why |
|--------------------|------|-----|
| `Event.Ctx(ctx)` | `KindSource`, `SourceEvent` | Sets the context of the event, and returns it |
| `Context.Ctx(ctx)` | `KindSource`, `SourceContext` | Sets the context of the Logger the Context builds |
| `zerolog.Ctx(ctx)`, `log.Ctx(ctx)` | `KindSource`, `SourceStored` | Returns the Logger stored in `ctx` |
| `Event.CreateDict()` | `KindChain`, not `SameAsRecv` | Returns a new event for a dict, with the context of its receiver |
| `Event.Discard()` | `KindNil` | Disables the event, and returns nil, not the event. A terminator on the disabled event still runs the hooks, with no context (#442) |
| `Context.CreateDict()` | `KindOther` | Returns a dict event. Tracing does not follow it back (a limitation) |
| `Logger.Output(w)` | `KindChain`, keeps `SourceStored` only | Builds a new Logger with `zerolog.New(w)`, and drops the context `Context.Ctx` set |
| `Logger.Write(p)` | `KindDirectLog` | Logs with `l.Log() ... Msg`, as `Print` does. Its name does not start with `Print` |
| `Logger.UpdateContext(fn)` | `KindInPlaceUpdate` | Changes the fields of the Logger in place, but not its context |

Type identity checks resolve aliases (`types.Unalias`) before comparing the
package path and type name, since go/types represents every alias declaration
as a `*types.Alias` node. Without that, a `type MyCtx = context.Context`
parameter would not be recognized as a context, and the whole function would go
unchecked.

### Exception: Direct Logging

For direct logging, `Classify` uses a **name prefix check**:

```go
// Detected (Print* prefix + void return)
logger.Print(...)
logger.Printf(...)
logger.Println(...)

// NOT detected (void but not Print*)
logger.UpdateContext(...)  // Configuration, not logging
```

This is necessary because `UpdateContext` also returns void but is not a logging method.

`Logger.Write` does not start with `Print`, so the prefix check does not find
it. It logs with `l.Log() ... Msg`, so a row of exceptions makes it direct
logging, as `Print` is. A use through `io.Writer`, such as `fmt.Fprint(l, "x")`, is not
seen.

`Logger.Print` builds its event from the Logger, as `Logger.Info` does, so the
event takes the Logger's context. The receiver is traced in the `traceLogger` state
(`loggerHasCtx`), and the call is reported only when the Logger has no
context:

```go
l := base.With().Ctx(ctx).Logger()
l.Print("x") // OK
```

The `Print` functions of `zerolog/log` use the global Logger. It is not
traced, so they are always reported.

## SSA Tracing

The tracing system follows SSA values backwards to find if context was set.
The `tracer` type in `internal/chain/tracing.go` does it. What a read from
memory can see is found by `internal/ssaflow`.

`ssaflow.Resolver`, in `resolve.go`, turns what `store.go` found into
sources, one at a time: a variable a closure captures becomes what the
variable bound where the closure is made holds when it runs, and a parameter
of a func literal becomes what each call passes for it, until only values
stored, or unknown, are left. The tracer judges each source, and every one
must have context. Each `Resolver` is told how its caller marks a parameter
in progress (`Enter`), so the tracer keeps that in its memo, and the other
users keep a set of their own.

One tracer serves a whole package. It keeps the verdict of each value it
traced, so it is not worked out again for the next call that reaches it,
or for a closure that reaches a value of the function it is declared in.

### Verdicts

A trace answers with a `verdict`, in `verdict.go`:

| Verdict | Meaning |
|---------|---------|
| `yes` | The value has context, or is a nil event that a method is called on or that is logged, which logs nothing |
| `no` | The value has no context, or it is not known |
| `neutral` | The value adds no source: a nil event as an edge of a Phi or a value stored, the zero value of a variable, or a value whose trace is in progress |

A value that may be one of several sources, such as a Phi, the stores that
reach a load, or the calls of a func literal, combines them with `all`:

| Sources | `all` |
|---------|-------|
| One is `no` | `no`, and the rest are not traced |
| At least one `yes`, the rest `neutral` | `yes` |
| None, or all `neutral` | `neutral` |

`some` is the other way round, for ways to find the same value, any of which
will do: what a pointer parameter points to, and the arguments of its
calls. At the
terminator, only `yes` counts. `neutral` is reported there: a value with no
source may be one whose stores the trace does not see, such as a variable
that a closure sets. So a nil event read directly, `var e *zerolog.Event;
e.Msg("x")` or `l.Info().Ctx(ctx).Discard().Msg("x")`, is `yes`, not
`neutral`.

#### Cycles

A value reached again while its trace is in progress is `neutral`, whatever
reaches it: an edge of a Phi in a loop, a store in a loop that reaches
itself, or a recursive call of a func literal. The edge that leads back adds
no source that the trace in progress does not see on its own:

```go
e := logger.Info().Ctx(ctx)
for range n {
    if cond {
        e = logger.Warn() // traced: no context
    }
    e = e.Str("k", "v")   // leads back to the loop's Phi: neutral there
}
e.Msg("x") // reported
```

`traceMemo` in `memo.go` keeps the verdicts, and marks the values in
progress, per trace state. A verdict that depends on a value in progress,
which is `neutral` only for now, is kept with the frame of that value, and
used again only while the frame is on the stack: a loop of many Phis is then
traced once, not once per path. A verdict that depends on no value in
progress below its own frame, `yes` or `no`, is kept for good.

### Walking the Control Flow

`ssaflow`'s `walk.go` walks the paths of a function block by block, from a
point before an instruction. `walkBack` goes backwards, latest instruction
first, and `walkFwd` and `WalkFwdIn` go forwards. The caller's visit
function tells what each path does at an instruction: go on, stop there, or
end the whole walk. The walk takes each block once, and calls back when a
path reaches the entry of the function.

| Walk | Direction | A path stops at | Kept to |
|------|-----------|-----------------|---------|
| `storeWalk.walkBefore`: stores that reach a read | Back | A store to the address, or its declaration | Through a Phi of pointers, the edges that hold the variable picked |
| `storeWalk.walkDeferred`: stores that reach the returns after a `defer` | Back | The same, or the `defer` | The blocks on a path through the `defer` (`walkThrough`) |
| `storeWalk.addStoresAfter`: stores after an escape of a variable declared in a loop | Forward | Its declaration on the next iteration | All |
| `eventQuery.ctxRunsBefore`: an `Event.Ctx` call before a terminator | Back | A `Ctx` call on the event, or a store of another event where it is read | Through a Phi it is read through, the edges that carry the event. Through a Phi of pointers it is loaded through, the edges whose place can hold it |
| `eventQuery.ctxSetAfterDefer`: an `Event.Ctx` call after a deferred terminator | Forward | A return, or where the event is made | All |

`WalkReachable` answers a narrower question: whether a path from a point
reaches another without running a given instruction. The in-place `Ctx`
check asks it to tell whether a value kept at a Phi or in memory still holds
the event of the latest run of a call in a loop (see
[Events made in a loop](#events-made-in-a-loop)).

#### Branches on Constants

go/ssa keeps both edges of a branch on a constant. `if true`, and `if debug`
for `const debug = true`, become an `If` on an `*ssa.Const`:

```go
e := log.Info()
if debug {     // if true:untyped bool goto 1 else 2
	e.Ctx(ctx)
}
e.Msg("x")     // not reported
```

`live.go` tells which blocks can run, and which edges control can take
(`LiveFlow`). The edge that the `If` never takes is dead. So is each block
that no path from the entry or the recover block reaches without such an
edge. go/ssa drops no block for `if false`. It keeps the branch on the
constant, and the block it never runs.

| Who asks | What it takes |
|----------|---------------|
| `walkBackStates`, `matchStoresBeforeBy` | The live predecessors of each block (`LiveFlow.pred`) |
| `walkFwd`, `WalkFwdIn`, `WalkReachable`, `Positions.following`, `runsOnEveryReturn` | The live successors of each block (`LiveFlow.Succs`) |
| Each look at the edges of a Phi, in `ssaflow` and `chain` | The edges from live predecessors (`LiveEdges`, `LiveEdgeValues`) |

Inside a dead block, every edge is still taken. A walk that starts there,
or a Phi there, sees what it saw before. A walk that starts in a live block
reaches only live blocks. `LiveFlowOf` finds the flow of a function once.
It keeps it by a weak pointer to the function, so the cache holds no SSA.

Only an `If` on a constant counts, so a path that can run is never dropped
(`liveConstCond`). The condition is an `*ssa.Const`, or a comparison of two
that `go/constant` defines: `==` and `!=` on two bools, two strings or two
numbers, and the order on two strings or two numbers that are not complex.
go/ssa makes such a comparison for each case of a `switch` on a constant
tag, and for the first check of `for range 1`:

```go
switch mode {  // t0 = 1:mode == 1:mode ; if t0 goto 1 else 3
case modeOn:   // for const mode = modeOn: always taken
	e.Ctx(ctx)
}

for range 1 {  // t0 = 0:int < 1:int ; if t0 goto 1 else 2
	e.Ctx(ctx) // the loop always runs once
}
```

The check of `for range 1` at the end of the loop is on a counter, so the
loop may still run again. go/types folds `!debug` and `cur == modeOn` into an
`*ssa.Const` already.

A loop with a counter, such as `for i := 0; i < 1; i++`, has no such first
check of two constants. Its only check is on a Phi of the counter, which the
back edge reaches too. So it is not folded (see
[Known Limitations](#known-limitations)):

```go
for i := 0; i < 1; i++ { // t2 = phi [0: 0:int, 2: t5] ; t3 = t2 < 1:int
	e.Ctx(ctx)           // the path that skips the loop is kept
}
```

The check is `0 < 1` only on the edge from the entry. `LiveFlow` tells the
edges of each block, not which edge a path came in by, so it cannot drop the
exit edge for that path alone.

`walkBackWith` carries a state on each path, and `WalkBackIn` shows it to
the visit of each instruction too, which may change it for the rest of the
path. A block is walked once in each state. `walkBefore` uses it to keep, on each path, the Phi that must still
point to the variable picked. `ctxRunsBefore` keeps the value the path
carries in place of the receiver, and the event it carries (`eventPath`).

### Closures and Func Literals

The tracer also keeps an `ssaflow.Closures` index, in `closure.go`, which it
shares with its resolvers. It indexes the tree
of an outermost function, the function and the func literals declared in it at
any depth, the first time a query reaches it, and keeps each answer:

| Query | Answer |
|-------|--------|
| `makersOf(fn)` | The `MakeClosure` instructions of `fn` in the function it is declared in |
| `bindingOf(fv)` | The value bound to a free variable where its closure is made |
| `aliasesOf(alloc)` | A local variable, and the free variables that stand for it in the closures that capture it, at any depth |
| `CallsOf(fn)` | Every call, go and defer statement that may run a func literal, through variables and Phis, or not ok when it may run where it cannot be seen |
| `funcsHeldBy(v)` | The values stored to a variable that is only stored to, loaded and captured |

SSA makes a func literal once, where it is written, so `makersOf` gives at
most one. `bindingOf` takes the last, and resolving a free variable takes
each, every one of which must give a value with context. The two rules agree
as long as that holds.

`store.go` asks only how a closure that captures an address runs where it is
made, `closureRunsOf`: the calls, go and defer statements of it, without
following it through a variable.

### Trace State

A value is traced in a `traceState`: its zerolog type, and the sources of
context that still count for it. Tracing starts in one of two states:

| State | Starts at | Sources that count |
|-------|-----------|--------------------|
| `traceEvent` | The receiver of a terminator | All |
| `traceLogger` | The receiver of a direct logging call (`loggerHasCtx`) | All |

At a call of a declared function, tracing asks `Classify`, then:

| The call | What tracing does |
|----------|-------------------|
| A `KindSource` whose source counts | Found, unless the context is fresh (see below) |
| A `KindNil` | A nil event: `neutral` as an edge of a Phi or a value stored, and found where a method is called on it or it is logged, as the constant `nil` is |
| A method of the traced type | Goes on from the receiver, in the same state. A `KindChain` keeps only the sources its result keeps |
| A `KindHandoff` that returns the traced type | Goes on from the receiver, as the receiver's type |
| For an event, a `KindHandoff` that returns a Logger | The same. This is for a value of another type, as below |
| Anything else | Not found |

`Logger.Output` keeps only `SourceStored`. So past it, a context that
`Context.Ctx` set does not count, and a Logger from `zerolog.Ctx(ctx)` still
does. The set stays narrowed through the handoffs between Logger and Context.

The first argument of an unknown function is traced in the state of the
function's result. A method expression read from a map is one:

```go
levels := map[string]func(*zerolog.Logger) *zerolog.Event{"info": (*zerolog.Logger).Info}
l := base.With().Ctx(ctx).Logger()
levels[level](&l).Msg("x") // OK: l is traced as an event
```

`l` is a Logger, traced as an event. An event is made from a Logger, so
`Context.Logger()` is followed back to the Context. A Logger and a Context
need no such case. The handoff that makes either one is a method of the
other, and tracing follows a method of the traced type anyway.

> [!NOTE]
> `zerolog.Ctx(ctx)` returns the logger stored in `ctx`. It does not attach
> `ctx` to the events of that logger. The analyzer still accepts it: the code
> took its logger from the context, which is a deliberate use of it.

### Fresh Contexts and Ctx in Place

A `Ctx` call given a fresh `context.Background()` or `context.TODO()` does not
set the context. It replaces the context in scope, so tracing stops there and
reports the chain. `isFreshContext` in `context.go` takes the semantics of
goroutinectx: every value the argument can be must be a call of one of the
two. It sees through a Phi and a conversion. For a load, every source that
`ssaflow.Resolver` finds must be fresh: the stores that reach it, in a local
variable, a pointer parameter, a variable a closure captures, or a field of
one, through where the closure is made and the calls of a func literal. A
global is not followed. A context derived from one, such as
`context.WithoutCancel(context.Background())`, is not fresh.

The tracer leaves out a store that a walk of the function does not see. For a
fresh context, that would report a context that is not fresh, so such a
variable is not fresh: one that a closure stores to, other than the one read
in and the functions it is declared in, or whose address is passed on, such as
to a call:

```go
bg := context.Background()
func() { bg = ctx }()
l.Info().Ctx(bg).Msg("x") // OK: a closure stores to bg
```

An address given to a func literal once, as in `f(&bg)`, is followed into
it. An address given to it more than once, as on two branches, is not, so
what the func literal reads there is not fresh (see
[Known Limitations](#known-limitations)).

A pointer that a closure loads from a variable it captures, such as a pointer
parameter, is what the variable holds (`closureHolders`). The variable must
hold only pointers to such variables, or to fields of them, and only be stored
to, loaded and captured. Then what it points to is fresh when the same holds
for each variable it can point to, and for each pointer loaded from it, and no
closure that the walk does not see stores another pointer in it:

```go
*pc = context.Background()                // pc is a parameter
func() { l.Info().Ctx(*pc).Msg("x") }()   // reported: *pc is fresh
```

`Event.Ctx` sets the context on the event it runs on, and returns that same
event. So an event whose chain has no `Ctx` call is still accepted when one
runs on it before the terminator on every path, with its result unused or not
(`eventIndex.eventCtxSetInPlace` in `event.go`):

```go
e := logger.Info()
e.Ctx(ctx)
e.Msg("x") // OK
```

The check is one query over the identity of the event. The sources of a
value are the events it can be. `eventOrigin` walks back through the methods
whose result is their receiver (`SameAsRecv` in the API table), such as
`Event.Str` and `Event.Ctx`, to the call that made the event. A Phi has the
sources of its edges. A read from memory has the sources of what
`ssaflow.Resolver` finds there. An event the function cannot tell, such as the caller's through
a pointer parameter, is a source of its own for each place it is read from.
So is one behind a pointer that is not in a variable, whose stores the
resolver cannot follow, such as `h.e` for a holder `h` a call returns, or
`(*pp).e`. Two reads through the same pointer, as `addressesMatch` takes
them, are of the same place (`ssaflow.MatchedPlaces`). A pointer that is a
global, or is read from one, is not: another goroutine may change what is
there between the two reads, so `gh.e.Ctx(ctx); gh.e.Msg("x")` is reported.

| Value | Sources |
|-------|---------|
| `logger.Info()` | Itself |
| `e.Str("k", "v")`, `e.Ctx(ctx)` | Those of `e` |
| A Phi | Those of each edge but nil |
| A load, or a field selected from a load of a struct | Those of each value stored that reaches it |
| A field selected from a Phi of struct values | Those of the same field of each load an edge leads to |
| The receiver of a method expression of a promoted method | Those of each value stored at the embedded fields |
| Anything else | Itself |

Each source of the terminator's receiver must then have a `Ctx` call, given
a context that is not fresh, on every path from the source to the
terminator. A `Ctx` call counts for a source when it runs on that source on
every run that gets to it (`eventQuery.counts`, #416):

- Its receiver can be that source alone, and is not nil there: no Phi on the
  way back has a nil edge, and no read can see nil stored. Or a nil check on
  the receiver itself rules nil out: every path to the call enters the arm of
  `if e != nil`, or the else arm of `if e == nil`, from the branch
  (`ssaflow.NonNilAt`, #447). For an event made in a loop, such a call must
  also run on the same iteration's event as the terminator on every path
  (`eventQuery.onRunOf`): the check rules out nil, not the event of the
  iteration before.
- Or its receiver is the Phi of events that the path carries in place of the
  terminator's receiver there, or a value of its chain, back through the
  methods that return the event (`eventQuery.onCarriedPhi`). Whichever event
  the Phi is, the call runs on it. `Event.Discard` returns nil, so a chain
  through it is not one.
- Or its receiver is another Phi with the same root as that Phi (#448). The
  root of a Phi is the Phi of events that every edge of it is, back through
  the methods that return the event, or else the Phi itself
  (`eventIndex.rootOf`). On every run, a Phi is the event of its root:

  ```go
  p := logger.Info()
  if c {
      p = logger.Warn()
  }
  q := p
  if d {
      q = p.Str("k", "v") // q = Phi(p, p.Str(...)), whose root is p
  }
  q.Ctx(ctx)
  p.Msg("x")              // OK
  ```

  When the carried Phi is not its own root, its block must dominate the
  call. The receiver holds the root as it is at the call, and the Phi holds it
  as it was where the Phi last ran. A walk back from a terminator carries a
  Phi only where it dominates, but the walk from a `defer` goes on out of a
  branch, or around a loop where the root runs again. In the loop, a `Ctx`
  call on the root can then run on another event than the one the deferred
  Phi holds (`badDeferredCtxOnRootRunAgainInLoop`). A Phi with a nil edge,
  or an edge of another event, is its own root.

A call on a value that can be another event, or nil, may write nothing to the
source:

```go
var e *zerolog.Event
if cond {
    e = o
}
e.Ctx(ctx)              // nil when cond is false
o.Msg("x")              // reported
if e != nil {
    e.Ctx(ctx)          // o here
    o.Msg("x")          // OK
}
```

A check of another value, or a call that a path gets to past the check, does
not rule nil out. Neither does a check of a value the receiver is a chain of,
such as `if e != nil { e.Str("k", "v").Ctx(ctx) }`, a false positive.

`Event.Discard` returns nil too, so a call on a Phi with an edge it returns
does not count either. That holds when `Discard` ran on the source itself.
`Discard` sets the level of the source to `Disabled`, and a terminator on a
disabled event writes nothing, but `msg` runs the hooks of the Logger on it
first, and a hook that reads the context of the event finds none (zerolog
`event.go:150-153`, before `write` checks the level at `:85`, #442):

```go
e := logger.Info()
d := e
if cond {
    d = e.Discard()     // nil, and e disabled
}
d.Ctx(ctx)              // nil when cond is true
e.Msg("x")              // reported: the hooks run on e with no context
```

When the call or the terminator's receiver is read from memory, the call
counts when it runs on no event the receiver cannot be, as the "Events stored
back" limitation says. So a call on another read of the same variable, or on
another variable the event was copied to, counts:

```go
h := holder{logger.Info()} // type holder struct{ *zerolog.Event }
h.Ctx(ctx)                 // t4 = *t1 ; t5 = t4.Event ; Ctx(t5, ctx)
h.Msg("x")                 // t6 = *t1 ; t7 = t6.Event ; Msg(t7, "x"), OK
```

The walk goes back from the terminator. A path ends at a `Ctx` call on the
source, and fails at the instruction that makes it. One that leads back to
the entry of the function fails when the function does not make the source,
as for a parameter. A path that does not carry the source needs no call for
it: it takes an edge of a Phi the receiver is read through that is nil,
another event, or one with context of its own, or it stores such a value
where the receiver is read from. Context of its own counts only when no `Ctx`
call given a fresh context can run on the source before the terminator, since
one before the edge replaces it (#414). One in a branch that returns, or after
the terminator, does not count (#446). For a deferred terminator, that is
before each return after the `defer`, so what the source has at the `defer`
is found for each return. A path that takes the edge of a Phi the
receiver is, back through the methods that return the event and through
reads from memory that see only that Phi, stored there before the read on
every path, as `(&box{e}).v` does, carries that edge before it, so only a
store where the edge is read from ends it (`eventQuery.carriedInto`,
`eventIndex.phiOf`). Only the Phi that the value the path carries is decides
where it goes on, when that value is not read from memory (#423). In a loop,
a Phi of a later block that it leads back to through the loop header gets
its value on this run after it, so its edges say nothing of it. So a path
back around a loop carries the event stored at the end of the iteration up to
where it is made or given:

```go
e := (&box{logger.Info()}).v.Ctx(ctx)
if cond {
    e = e2              // this path carries e2, not what is read from the box
}
e.Msg("x")              // reported
(&box{e}).v.Msg("x")    // reported: e, read back
```

```go
e := logger.Info()
e.Ctx(ctx)              // in place, on the first iteration
for range n {
    e.Msg("x")          // OK
    e = logger.Warn().Ctx(ctx) // of its own, on the later ones
}
```

```go
e := logger.Info().Ctx(ctx)
for range n {
    e.Msg("x")          // reported: e2 on the later iterations
    e = e2
}
```

A read from memory sees the last store there on a path, so a path that
passes a store of a value the receiver is read through carries that value
before it (`eventQuery.carryStored`). A Phi stored only after the read, as in
a loop that keeps the event for the next iteration, is not the one the read
sees where the path first gets to the Phi, so it decides no edge there
(`eventIndex.currentIn`). A path that gets to a store of nil where it is read
from, or to the Alloc it is in, holds no event, when only the stores the walk
sees write there (`eventQuery.holdsNone`). Where it is read from is the place
of the read the value it carries is, not the places read on the way back
from what is stored there or from the edges of a Phi, which count once the
path passes the store or takes the edge (`eventIndex.readNowOf`). A path that
gets to where its event is made, before it passes a store of it there, does
not carry that event:

```go
b := &holder{nil}       // b.e holds nil on the first iteration
e := logger.Info()      // not in b.e yet on this path
for range n {
    if b.e != nil {
        b.e.Msg("x")    // OK: the event of the iteration before
    }
    b.e = e
    e.Ctx(ctx)          // in place, after the store
    e = e2.Ctx(ctx)
}
```

A load through a Phi of pointers, such as `h.e` after `h := &holder{e}; if
cond { h = q }`, reads another place on each edge. A path that takes an edge
carries the event only when the place that edge reads can hold it, as a walk
of that place alone from the load finds (`eventQuery.sourcePicked`). The
event the function cannot tell at the place loaded is, on the path, the one
at the place of the edge, such as the caller's event at `q.e`. A `Ctx` call
on `q.e` counts for it there, and a store to `q.e` of another event ends the
path:

```go
h := &holder{logger.Info().Ctx(ctx)}  // this path carries only this event
if cond {
    q.e.Ctx(ctx)                      // the caller's event at q.e
    h = q
}
h.e.Msg("x")                          // OK
```

A func literal called where it is made, as an IIFE is, runs at each call,
and so do the `Ctx` calls it makes on every run: those on the same events
when every path from the entry of the func literal to a return passes one of
them, as on both branches of an `if`. Such a `Ctx` call counts at the call of
the func literal, with the events it runs on there (`addClosureCtxCalls`). A
`go` or `defer` statement runs the func literal at another time, and is not
such a call:

```go
e := logger.Info()
func() { e.Ctx(ctx) }() // counts here
e.Msg("x")              // OK
```

An event the func literal cannot tell, at a place it reads through a pointer
it loads from a variable it captures, such as the caller's event at `h.e`
for a pointer parameter `h`, or an element of a captured slice, is taken at
the call for the event at the same place through the variable bound there.
That place goes through the same loads of the variable, such as both of
`(*pp).e`, which the same stores reach as reach the call, and the func
literal must not store to the variable before its own load
(`MatchedPlaces.KeyAtRun`). The read may be in a func literal nested in it,
any number of levels down. Each func literal in between must capture the
variable from the one it is nested in, and store nothing to it or through it
(`matchRunsOut`):

```go
func f(ctx context.Context, h *holder) {
    func() { h.e.Ctx(ctx) }() // the caller's event at h.e
    h.e.Msg("x")              // OK: the same event
}
```

A func literal that reads the place only through the func literals it calls,
such as one on each branch of an `if`, has no read of its own to take the
place to. To tell whether those calls run on the same event on every path,
the two reads are matched with each other instead: the same selections
through the same loads of the same variable of the func literal, which it
captures and stores nothing to or through (`MatchedPlaces.SameAtRuns`).
Each call then counts in turn where the func literal is called:

```go
func() {
    if cond {
        func() { h.e.Ctx(ctx) }()
    } else {
        func() { h.e.Ctx(ctx) }() // the same event at h.e
    }
}()
h.e.Msg("x")                      // OK
```

The index keeps the sources of each value it was asked about, as a set, and
the `Ctx` calls of each function, with those of the func literals it calls
in place, at each call. A function with no `Ctx` call is not
walked at all. The walk looks at a `Ctx` call only where it meets one, and
compares the sources of the call with those of the receiver once per query.
`TestEventQueryWorkIsQuadratic` counts that work for two shapes that took
more than quadratic time before (#247), and checks that it grows no faster
than the square of the number of terminators.

A `Ctx` call given a fresh context replaces the context of the event, so the
last `Ctx` call on a path decides. Such a call counts when it can run on the
source, on the same run of it (see below), since on some run it replaces the
context of the source (#416). It counts too when it runs on the Phi of events
that the path carries in place of the receiver there. Either of the two may
be read back from memory, as `(&box{e}).v` is. Whichever event that Phi is,
the call replaces its context (`eventQuery.onCarried`). A store of such a
Phi after the call keeps the fresh context, as a store of the source alone
does, since a path takes each edge of the Phi in turn.

The call may also run on another Phi that shares an event with the receiver:
an edge of the receiver's Phi (#431), or a Phi that takes the receiver as an
edge (#438). The walk back takes that edge only above the call, so the Phi it
carries at the call is not the call's receiver. The call still counts for
each event the two Phis share, as for any value that can be the source. A
fresh call after the terminator, or in a branch that returns before it, is
not on a path the walk takes, so it does not count:

```go
f := logger.Info().Ctx(ctx)
if a {
    f = logger.Warn().Ctx(ctx)
}
e := logger.Error().Ctx(ctx)
if b {
    e = f
}
f.Ctx(context.Background()) // with b, e is the event f is
e.Msg("x")                  // reported
```

A `Ctx` call given the context in scope on the same value after the fresh
call undoes it, when it is the first such call after it on the path, and
nothing between makes the value again (#467). On every run, the two run on the
event that value is, so the second gives that event back the context. It need
not count for the source: here `f` can be two events, and is not the Phi the
walk carries:

```go
f.Ctx(context.Background())
f.Ctx(ctx)                  // the event f is has ctx again
e.Msg("x")                  // OK
```

The walk back remembers the receiver of the last such call it passed, and
forgets it where the value is made, as a Phi is made again around a loop
(`eventPath.set`, `eventCtxCall.undoneBy`). The walk to the returns after a
`defer` remembers the receiver of the fresh call it found last, and what it
had found before it (`eventReturnPath.undo`). When that walk ends with no
`Ctx` call found, the walk back from the `defer` starts with the receiver of
the first such call after it, so a call after the `defer` undoes a fresh one
before it (`eventReturnPath.first`). It does not when a path from the `defer`
can make the value again. A call on another value, before
the fresh one, on some paths only, or after the terminator does not undo it.

When the call is read from memory, a call counts only when it runs on the
source alone. So does it for a receiver read from memory, but past the store
of what the receiver reads, where the path carries the value stored, or when
the read sees one Phi stored before it on every path (`eventIndex.phiOf`,
`eventQuery.carriedByMemory`). So does it once the walk to the returns after a
`defer` no longer carries the receiver:

| Chain of the receiver | Reported when |
|-----------------------|---------------|
| Has no context | A path from the source has no `Ctx` call given the context in scope, or a fresh one after the last such call |
| Has context | A path ends with a fresh `Ctx` call on the source, with no `Ctx` call given the context in scope after it |

```go
e := logger.Info().Ctx(ctx)
if detached {
    e.Ctx(context.Background())
}
e.Msg("x") // reported: Background on one path
```

```go
e := logger.Info().Ctx(ctx)
if cond {
    e = logger.Warn().Ctx(ctx)
}
e.Ctx(context.Background()) // on the event e is, on each path
e.Msg("x")                  // reported
```

A store of the event after the fresh `Ctx` call, or a Phi that picks it,
carries the fresh context, though the value stored has context in its own
chain, as `e` does for `e := logger.Info().Ctx(ctx)`. Only a value that may
be another event ends the walk there.

A function with no fresh `Ctx` call is not walked for a receiver whose chain
has context. A fresh `Ctx` call in a func literal called in place is not
looked at.

A deferred terminator runs at each return after the `defer` statement, so
for one the last `Ctx` call on the source on each path from the `defer` to a
return decides. A path with none keeps what the source had at the `defer`. A
path that makes the source again, in a loop, has another event there.

The walk carries the receiver while it holds the deferred event, so that a
fresh `Ctx` call on its Phi counts (`carriedOn`). A path that runs the Phi
again, in a loop, goes on without it, unless the edge it takes there still
holds the deferred event: the receiver, a Phi that took the receiver on the
path, or the source alone, made once in the function.

#### Events made in a loop

A call in a loop makes an event on each run, so the call alone does not name
one event. `eventRunGraph` in `event.go` follows a receiver back to each such
call with the point where each value on the way is used, and tells which
runs it can hold (`eventRuns`):

| Run | When | Example |
|-----|------|---------|
| Latest | No path kept the event past another run of the call | `e := logger.Info(); e.Msg("x")` |
| Earlier | The event was kept at a Phi, a load or in memory, and every path from there to the use runs the call again | `last`, kept from the last iteration |
| Any | A store at an index computed in the loop, read at another index | `evs[i] = logger.Info()` in a loop, then `evs[1]` |

A `Ctx` call counts for the terminator only when the two can hold the same
run. Any run can be the same as any other, except two elements at different
constant indices.

```go
var last *zerolog.Event
for range n {
    e := logger.Info()
    if last != nil {
        last.Ctx(ctx)   // an earlier run
        e.Msg("x")      // the latest run: reported
    }
    last = e
}
```

When the receiver holds only earlier runs, the walk back does not fail at
the latest run of the call. It goes on before it, where a `Ctx` call on any
run counts, and fails at the run before. So a `Ctx` call on each event before
it is kept for the next iteration counts. Each path goes on before it with the
value it carries there, not the receiver: for `(&box{evs[1]}).v`, a path that
passed the store into the box carries `evs[1]`.

Any run can be the latest when a path from the store to the read does not run
the call again. With `s[k] = logger.Info().Ctx(ctx); s[m] = logger.Info()` in
a loop, `s[k]` can hold the event made after the one with context, since `m`
can be `k` (#451). The walk back then fails at the latest run.

A `Ctx` call in a func literal called in place, on an event it reads from a
variable it captures, is followed from where the func literal is called: a
read of the variable bound there, as the call runs it (`recvAtRun`). So
`func() { last.Ctx(ctx) }()` holds the same runs as `last.Ctx(ctx)` would at
that call. The read may be in a func literal nested in it, as for
`MatchedPlaces.KeyAtRun`, and may reach the `Ctx` call through values of the
func literal that hold it, as `(&box{last}).v` does.

Only calls that can run again after they run, in a loop, get this check, so
the graph is not built for the others.

### Common SSA Patterns

`traceCommon` in `internal/chain/tracing.go` handles shared patterns:

- **Phi nodes** - Conditional assignments (all branches must have context)
- **UnOp** - Pointer dereferences
- **Alloc** - Local variable allocation (traces stored values)
- **FreeVar** - Closure captured variables
- **Parameter** - A parameter of a func literal that is only called where it is written, as an IIFE is, takes the argument of every such call, including calls from closures that capture the variable it is kept in, and calls of a variable or a Phi that may hold another func too. A parameter of a declared function, or of a func literal passed on, is not known
- **Result of a call of a func literal** - What each return of the func literal returns, with what this call passes for each of its parameters. The tracer sums up each func literal once, the same for every call (`summarizeLiteral`): the sources of what it returns, with a parameter, or a read of one from memory, left as a hole for each call to fill. A parameter returned, a chain of event methods on one (unless a method of the chain sets the context), a Phi of such values, a load of what was stored from one, such as `h.e` for `h := holder{e}`, and the result of a call of a func literal, itself included, all go back to the holes. So does a pointer parameter returned: what is there is what the func literal's stores that reach the return left, or what this call passed there. The resolver leaves a read of a parameter of the func literal to each call (`Resolver.Summarized`, `ResolveParam`). Func literals that call each other, or one that calls itself, make a group (a strongly connected component), found as Tarjan's algorithm finds one. The first of the group to be summed up walks the group again, each summary in it once a pass, until no summary in it gains a source, so a hole two calls deep is found, and the cost grows with the size of the group, not exponentially. Then this call's result is `all` of the sources, with its own argument for each hole. It is never also traced through every call of the func literal: in a loop that feeds a call its own result, a merge with `some` on that cycle would answer by the node the trace enters at, or by the terminator traced before (#408, #441). Any other value the func literal returns, such as a variable it captures, is traced as it is
- **FieldAddr/Field** - Struct field access. A field or element selected from a struct or array value loaded whole is read from the same selection of the address it is loaded from. One selected from a Phi of such values is read from each load an edge leads to, and every one must have context (`ssaflow.LoadedSelection`). Each read keeps the edges it is taken through, so that the in-place `Ctx` check still tells, at a Phi at the top of a loop, the event of an earlier iteration. A pointer read that way is followed by `storePointers` the same way:

  ```go
  w := wrapper{&a}         // type wrapper struct{ *zerolog.Logger }
  if cond {
      w = wrapper{&b}
  }
  w.Info().Msg("x")        // t18 = phi(t12, t16).Logger: reads t10.Logger and t14.Logger
  ```
- **Store tracking** - The stores that reach each read of an address

#### Stores That Reach a Read

A variable whose address is taken is read from memory. Real zerolog takes that
address for every `Logger.Info()` call, since the method has a pointer
receiver, so `l.Info()` reads `l` through `&l`.

`storesReaching` in `ssaflow`'s `store.go` walks the control flow back from
the read, and stops each path at the first store to the address. Only the
stores where a path stops can be what the read sees, and every one must have
context:

| Code before `l.Info()` | Stores that reach it | Reported |
|------------------------|----------------------|----------|
| `l := base` then `l = l.With().Ctx(ctx).Logger()` | The second | No |
| The second on one branch of an `if` only | Both | Yes |
| The second on both branches of an `if` | Both updates | No |

A store whose value loads from the same address, such as
`l = l.With().Str("k", "v").Logger()`, is an update. It is traced like any
other value: its load is a read, with stores of its own that reach it. An
update in a loop reaches itself, and is `neutral` there, as a Phi edge that
leads back to the Phi is (see [Cycles](#cycles)).

| Where a path stops | What it carries |
|--------------------|-----------------|
| A store to the address | The value stored |
| A store of the whole struct or array that holds it | What reaches the same field of the aggregate copied in |
| The declaration of a local variable | Its zero value, which has nothing to trace |
| The entry of the function, for a pointer parameter | The caller's value, which is not known, so it is reported |
| The entry of a func literal only called where it is written, for a pointer parameter | What is at the same field of each argument when its call runs |
| A copy of a struct or array parameter of such a func literal | What is at the same field of each argument when it is loaded |
| The entry of a closure, for a variable it captures | What can be in the variable when the closure runs: what reaches the `make closure` and the stores after it, or what reaches the returns after a `defer` of it |

This holds for a local variable, a pointer parameter, a captured variable, and
a field or element of one, wherever the read runs. A field of a global, or of
a struct reached through a pointer that is not in a variable, is walked for
the same way, through the stores that the function makes through the same
pointer (see [Pointers Not in a Variable](#pointers-not-in-a-variable)).

A field read through a Phi of pointers, such as `h.l` after
`h := &holder{...}; if cond { h = &holder{...} }`, with no store through the
Phi itself, has what each variable the Phi may point to holds there. Each one
is walked from the read along the paths on which the Phi points to it (see
[The Leaves of a Pointer](#the-leaves-of-a-pointer)). Every value that
reaches the read must have context. A Phi that may point to more than a few
variables is not walked. A `defer` statement takes the pointer when it runs,
and reads what it points to at the returns after it: the walk goes back from
each return to the statement, and from there along the paths of the Phi. A
`go` statement reads it at any point after: the walk goes back from the
statement, and every store after it counts too.

A pointer the Phi picks that is not in a variable, such as `b.p` read from a
pointer parameter, is walked for as below (see
[Pointers Not in a Variable](#pointers-not-in-a-variable)), along the same
paths back to where it is made, and on from there on every path. A path that
gets back to where it is made, as for `zerolog.Ctx(ctx)`, carries what tracing
the pointer itself finds. When no path carries a store or such a pointer, the
Phi is not walked. The same holds for such a pointer made after the Phi, as in
a loop. A pointer receiver that a Phi picks is such an address too
(`Resolver.ResolvesThrough`):

```go
p := b.p      // b is a pointer parameter, and *b.p has ctx
if cond {
    p = l     // *l has ctx too
}
p.Info().Msg("x") // reads *b.p on one path, *l on the other: not reported
```

When the read is not known, such as for an address that a Phi picks, every
read of the address counts. An instruction that passes the address on, such
as a closure that captures it, may read it later, so every store after it
counts too. A closure that is only deferred runs at the returns after the
`defer` statement, so the stores that reach those returns count instead. For
a variable declared in a loop, the deferred closure is read as an escape:
each iteration defers a closure of its own, which reads the variable of that
iteration, while the walk back from a return meets the stores of the last
iteration first. A closure that is only called runs at each call, and the
stores that reach the calls count. For a closure nested in another, the walk
from its calls gets back to the entry of the outer body, where the variable is
one the outer closure captures, and goes on from where the outer closure runs
(`reachEntry`, `yieldStored`, `yieldFreeVar`). A nested closure that is only
deferred runs at the returns of the outer body after the `defer`, so the walk
goes back from those returns (`storeReturnsAfter` takes the returns of the
function the `defer` is in), and on from where the outer closure runs. The
captured variable is a `FreeVar` in the outer body, never one declared in a
loop there. A nested closure that escapes, or a `go` statement in the outer
body, may run after the outer closure returns (#473). Its walk is late
(`storeWalk.late`): the place it records at the entry of the outer body is late
too (`storeCaptured`), and the walk for the outer closure then takes the stores
after each of its calls as well as those before. A deferred outer closure runs
at a return, after which the function stores nothing, and the walk for one
that escapes already takes the stores after it is made. A Phi passes the address on only from the edges that are the
address, so the walk starts at the ends of those predecessors. On another
edge the Phi points elsewhere, and that edge may not even run the declaration
of a variable declared in a branch or a loop. For a variable declared in a
loop, the stores after an escape count only up to its declaration on the next
iteration, since the stores after that are to another variable.

#### Elements at a Variable Index

An element at an index that is not a constant, such as `arr[i]`, may be any
element. A store to an element, through another `IndexAddr` or the same, is
one of three kinds for a read of `arr[i]` (`Place.covers`):

| Store before the read | Kind | What the walk does |
|-----------------------|------|--------------------|
| `arr[i] = v`, or `*p = v` with `p := &arr[i]`, when `i` has one value (below) | Must | Records `v` and stops the path |
| `arr = [2]zerolog.Logger{a, b}`, a store of the whole array | Must | Follows the copy, at `[i]` of the array copied in |
| `arr[0] = v`, `arr[j] = v`, or `arr[i] = v` with `i` computed in a loop | May | Records `v`, and goes on |
| `arr[0] = v` for a read of `arr[1]` | None | Goes on |

The same holds the other way: for a read of `arr[0]`, a store to `arr[i]` is
a may store. A store that may write the element, or not, does not hide a
store before it, since the value before may still be the one read. What it
stores may be read too, so it must have context, like every other value that
reaches the read. A store that writes the element on every run stops the
path, as a store to a variable does:

```go
p := &arr[i]
*p = base.With().Ctx(ctx).Logger() // must: reaches the read
arr[0] = base                      // may: reaches it too, when i is 0
p.Info().Msg("x")                  // reported: arr[0] lacks ctx
```

Two elements at the same index are the same element only when the index has
one value wherever the walk meets it: a parameter, a free variable, or an
instruction outside a loop (`storeWalk.indexOnce`). Two loads of one local
variable are one index value too, when the variable is stored once, outside a
loop, before each load and each closure that captures it, and is otherwise
only loaded (`storeVariableOnce`). A parameter that a closure captures is such
a variable, so `s[i] = l; func() { s[i].Info() }()` reads the element stored. An index that a loop
computes, such as the index of a `for i := range arr`, has another value on
each iteration, so a store at it on an earlier iteration is to another
element. Each store at it is a may store. A store on the same iteration is
taken for one too, which loses precision, never a report (see
[Known Limitations](#known-limitations)).

A range over an array value reads each element at a variable index, from the
array loaded before the loop. The store of each element is a may store, so
every element must have context.

The same holds for an element of a slice that `make` returns, whose root is
a pointer that is not in a variable (see
[Pointers Not in a Variable](#pointers-not-in-a-variable)).

`Logger.UpdateContext(fn)` neither stops a path nor reads the Logger.
zerolog keeps only the fields `fn` writes, and drops the context
`Context.Ctx` sets in it, so the Logger has the context it had before. The
walk learns this from `Model.LeavesReceiver` (see
[The Library Model](#the-library-model)).

#### Places

`place.go` models an address as a `Place`: a root, the variable or pointer
the address is in, and a path of selections from it, outermost first.
`PlaceOf(addr)` builds one from the `FieldAddr` and `IndexAddr` instructions
of an address. A selection is a `sel`:

| Selection | `sel` |
|-----------|-------|
| A field, of an address or of a struct value | `field` |
| An element at a constant index | `index`, the constant |
| An element at any other index | `operand`, the index value, with no `index` |

`sel.same` is the test of whether two selections are the same, on their own.
Two fields are the same when their numbers are. Two constant elements are the
same when their values are, whatever the type of the constant. An element at
a variable index may be any element, so it is the same as no selection, not
even one at the same index.

`Place.covers` tells how much of a place a store to another place writes:
`coverMust`, `coverMay` or `coverNone`. It compares the selections as
`sel.same` does, and takes two elements for the same element when the
caller says that their indexes are one value. Any other pair of
elements, one of them at a variable index, is `coverMay`. See
[Elements at a Variable Index](#elements-at-a-variable-index).

`Place.Key` gives a place in a form that `==` can compare, for a map key. It
spells each element by its operand: a constant by its value and type, and a
variable index by the value. So the key, unlike `sel.same`, tells apart
`a[1]` and `a[uint8(1)]`, and takes two elements at the same variable index
for the same.

`isTrackedRoot` tells whether every store to a place with that root can be
seen in the function alone: a local variable, a parameter, or a variable a
closure captures. A global, or a pointer the function loads, can be changed
anywhere. A walk back from a read is only done for a tracked root, or for a
root that is a pointer read from memory, through what it points to (below).

#### Pointers Read From Memory

A struct reached through a pointer in a field, embedded or not, is at an
address whose root is the pointer, loaded from that field:

```
t1 = new pointedLogger (complit)
*&t1.l = base                 // the logger, stored in the struct pointed to
*&t0.p = t1                   // h := pointedLoggerHolder{p: t1}
t3 = *&t0.p                   // the pointer, read from h.p
Info(&t3.l)                   // h.p.l.Info(): t3 is t1
```

`storePointers` follows such a pointer to what it can point to: what the
stores that reach its read left in the field. The address is then walked for
as an address in each of those, with the same selections, from the read
(`t1.l` above), along the paths on which the pointer is that one (see
[The Leaves of a Pointer](#the-leaves-of-a-pointer)). Every value that reaches
it must have context. A Phi of pointers among them is walked for each pointer
it picks, and is not followed when it picks more than `storePickedMax`.

| The pointer is read | What it can point to |
|---------------------|----------------------|
| From a field or element of a tracked root, or of a struct value loaded from one | What the stores to that place left there |
| From what another such pointer points to | The same, through that pointer first |
| From a variable a closure captures, as the closure starts | What the variable bound where the closure is made holds when the closure runs (below) |
| And a store reaches it from a pointer parameter, or anything else not known | Not followed. The stores through the pointer itself are walked for (below) |

A nil pointer has nothing to read, and is left out. So is a path of the walk
that leads back to the entry of the function without making the struct a
pointer points to: the pointer is another one there. In the walk for each
variable, a store through another read of a pointer is a store to the
variable when that pointer can point to it: one that stops the path when it
can point to that variable only, and a may store otherwise. That pointer
may point to another pointer read from memory, as one copied from a captured
parameter in a func literal does, and it is followed through each in turn.
A pointer copied back and forth, in a loop, is followed once. A pointer that
cannot be followed is taken to point elsewhere, as a write through another
reference is not seen (see [Known Limitations](#known-limitations)).

```go
h := pointedLoggerHolder{&pointedLogger{base}}
h.p.l = base.With().Ctx(ctx).Logger() // through another read of h.p: stops the path
h.p.l.Info().Msg("x")                 // not reported
```

The walk for a variable read where it is, such as `l` for `l.Info()`, takes
such stores too. A store through a pointer read back from a field where `&l`
was put is a store to `l` (#381). It stops the path when the field can hold
`&l` only, and is a may store otherwise:

```go
h := box{p: &l}                       // t3 = &t2.p ; *t3 = t0 ; t4 = *t2 ; *t1 = t4
*h.p = base.With().Ctx(ctx).Logger()  // t6 = *&t1.p ; *t6 = ..., and t6 is t0
l.Info().Msg("x")                     // Info(t0): not reported
```

`storePointers` keeps what each pointer can point to, and a pointer reached
again while it is followed is not followed again. A walk that another walk
starts, such as one for what a place holds (`storeGuard.holdsOnly`) or for
the variable a closure binds, shares the `storePointers` of that walk
(`storesReachingWith`).

A closure that captures a pointer variable reads it as a free variable, and
loads the pointer at each use. What the free variable holds as the closure
starts is what the variable bound at the `MakeClosure` holds when the closure
runs (see `storesReachingClosure`). Each pointer found there is a target, and
the walk for it goes from the read back to the entry of the closure, then on
in the function that makes the closure, from where the closure runs: before
each call of a closure that is only called, at the returns of one that is only
deferred, and from where it is made, with every store after it, otherwise
(`storeWalk.walkOut`). The walk keeps to the paths on which the variable holds
that target where the closure runs. A pointer that is not in a variable there,
such as one a call returns, is walked for as below:

```go
p := zerolog.Ctx(ctx)
if a {
    l := base                         // on a path where p is still the logger of ctx
    if b {
        l = base.With().Ctx(ctx).Logger()
        p = &l                        // the only store that makes p &l
    }
}
func() { p.Info().Msg("x") }()        // p is &l only after the store with ctx: not reported
```

Each target keeps the closures that lead from the read out to the function it
is in. A pointer found there may itself be read from memory, as for
`hh.h.p.l` or a pointer copied from another field. It is followed in the same
way, and the walk for what it points to goes out of the same closures:

```go
a := pointedLoggerHolder{&pointedLogger{base.With().Ctx(ctx).Logger()}}
h := pointedLoggerHolder{a.p}           // t5 = *&a.p ; *&h.p = t5
func() { h.p.l.Info().Msg("x") }()      // h.p is t5, which is a.p where h is made
```

A copied pointer that cannot be followed, such as one read from a pointer
parameter, is walked for as a pointer not in a variable (below): a store
through the same pointer, read from the same place, is what the copy points
to.

```go
*b.p = zerolog.Ctx(ctx).With().Logger() // b is a pointer parameter
h := loggerPtrBox{b.p}                  // t3 = *&b.p ; *&h.p = t3
h.p.Info().Msg("x")                     // h.p is t3, and t3 is the b.p stored through
```

```go
p := newHolder()
p.log = base.With().Ctx(ctx).Logger()  // t2 = *t0 ; *&t2.log = ..., and t2 is t1
go func() { p.log.Info().Msg("x") }()  // t0 = *p ; Info(&t0.log), and t0 is t1
```

#### The Leaves of a Pointer

A pointer that a Phi picks, or that is read from memory, can be one of
several values on different paths. Its *leaves* are the values it can be in
the end: the edges of the Phi, what the stores to where it is read from left
there, through each pointer read from memory among them, and what a variable
a closure captures holds where the closure runs. A leaf is a variable, a
pointer parameter, or a pointer not in a variable, such as
`zerolog.Ctx(ctx)`. `storesReachingLeaf` walks for each leaf from the read,
and every path carries a guard (`storeGuard`, `storePath`): what must still
hold, going back from the read, for the pointer to be that leaf there.

| What the path needs | Where it changes | Into |
|---------------------|------------------|------|
| A value must be the leaf: a Phi, a load, a field of a loaded struct | The top of the block of the Phi; the load | The edge of the predecessor; the place loaded from |
| A place must hold the leaf | A store to the place; the entry of a closure | The value stored; the same place in the variable bound where the closure runs |
| Nothing: the pointer is the leaf | | |

A path whose guard gets to another value, such as another edge, nil, or a
store of another pointer, does not hold the leaf, and is dropped. A path that
gets back to the entry of the function the leaf is in, with the guard not
resolved, is dropped too. A place in what a pointer read from memory points
to is the same place in the variable the pointer points to, when that is the
only one.

Before the guard is resolved, a path is between the read and where the
pointer gets to be the leaf. A store to the leaf there is kept on the path,
and counts only when the path resolves later. The path stops for the leaf at
a store that writes it every time it runs, as for a variable, and goes on for
the guard alone. A store through a pointer loaded from the guarded place, in
the same block, with no store to the place between, is a store through the
leaf on that path:

```go
p := zerolog.Ctx(ctx)
if other {
    l := base.With().Ctx(ctx).Logger()
    p = &l
}
b := &loggerPtrBox{p}
func() {
    if cond {
        *b.p = base                   // through the leaf, on each path: kept
    }
    defer func() { b.p.Info().Msg("x") }() // reported: base on either path, when cond is true
}()
```

A place may hold one pointer on every path, where a store through that
pointer runs. When the guarded place does, the store is through the leaf
too (`storeGuard.holdsOnly`). So is a store through what the place a value
that must be the leaf is loaded from holds. So a Phi put in a struct field
is the pointer read back from the field, when the field holds that Phi
alone:

```go
p := &a
if other {
    p = &b
}
h := box{p}
*p = base.With().Ctx(ctx).Logger()    // h.p holds p only: through the leaf, on each path
h.p.Print("x")                        // not reported
```

A field that the pointer is copied into from another field, such as `o.v`
in `o := outer{h.p}`, holds the Phi alone too, when `h.p` does where it is
loaded (#379). A store of that load is followed back to the field it loads,
and so on.

A deferred call takes its receiver at the `defer` statement. A store after
the statement, through the pointer the receiver was loaded as, counts in
the same way. So `defer (&box{p}).p.Print("x")` before that store is not
reported. A field that may hold another pointer there, such as after
`h.p = &c` on a branch, does not hold the Phi alone. Then the store is not
seen (see [Known Limitations](#known-limitations)).

Where the leaf is made, met before the guard is resolved, drops what the path
kept: in a loop, that store was to the leaf of a later iteration, and the
Phi reads the one of the iteration before.

```go
p := l1                               // *l1 has ctx
for range n {
    q := new(zerolog.Logger)          // drops the store below
    *q = l                            // to the q of this iteration
    p.Print("x")                      // p is the q of the iteration before: not reported
    *q = l.With().Ctx(ctx).Logger()
    p = q
}
```

A closure run by a `go` statement, or passed on, may run after the function
stores to the guarded place again. A path that gets out of such a closure is
then taken as resolved, as the walk cannot tell which store the closure
sees. The walk gives up, and the pointer is traced as a value, on a
store that may write the guarded place or not, such as one at a variable
index, on a guarded place read through a pointer that may be one of several,
and on more than one store kept on a path that may write the leaf or not.

#### Pointers Not in a Variable

Some pointers are not in a variable, or are read from one that can change
where the function does not see it: a pointer a call returns, a Phi of
pointers, a receiver that a closure captures, which is loaded again at each
use, `(*pp).log`, `arr[0].log`, `h.m.log`, or a global. When `storePointers`
cannot follow such a pointer, `storesReachingPointer` walks back from the
read for the stores through the same pointer, and stops each path at the
first one, as for a variable. A store through another load of the pointer is
a store through the same pointer when `addressesMatch` says so: the same
stores to where it is loaded from reach both loads (see
[Address Matching](#address-matching)).

```
t1 = *t0 ; *&t1.log = v   // reaches the read
t8 = *t0                  // where the pointer is made
Info(&t8.log)             // reads t8.log, and t8 is t1
```

A store through a pointer read back from a field where the pointer was put
is a store through the same pointer too (#390). The walk follows the
pointers read from memory, as the walk for a variable does (see
[Pointers Read From Memory](#pointers-read-from-memory)). What the field can
hold is the pointer, or another load of it that `addressesMatch` takes for
the same pointer. The store stops the path when the field can hold only
that one, and is a may store otherwise:

```go
v := base.With().Ctx(ctx).Logger()
h := box{p: m.f}                      // t3 = *&m.f ; *&h.p = t3
*h.p = v                              // t5 = *&h.p ; *t5 = v, and t5 is t3
m.f.Info().Msg("x")                   // t7 = *&m.f, and t7 is t3: not reported
```

Something between may put another pointer in the field, or at `m.f`, where
the walk cannot see it (`storeWalk.isRoot`). A call may, and so may a `go`
or `defer` statement. So may a store of such a pointer, other than to a local
variable. Each must not be on a path from where the pointer is put in the
field to where the field is read (`storeQuietBetween`). For another load of
the pointer, they must not be on a path from the first load to the second
either. Nor may the pointer be made again first, as in a loop. Otherwise the
walk is done again without following such fields, as before (see
[Known Limitations](#known-limitations)):

```go
h := box{p: m.f}
reset(m)                              // may put another pointer at m.f
*h.p = base.With().Ctx(ctx).Logger()  // not followed
m.f.Info().Msg("x")                   // reported
```

| Where a path gets | What it does |
|-------------------|--------------|
| A store through the same pointer | Records the value, and stops (or goes on for a may store) |
| Where the pointer is made, a load | Goes on, up to a store of another pointer where it is loaded from, or the declaration of that variable. A store there of a parameter, as SSA makes for a struct parameter, carries the caller's value. A copy there of a whole struct loaded from memory goes on past the copy (below) |
| Where the pointer is made, any other instruction, such as a call or a Phi | Stops, and carries what tracing the pointer itself finds, for an address that is the pointer itself. Otherwise carries nothing |
| The entry of a closure, past where the pointer is made, when the closure reads it from the variables it captures | Goes on before each call of the closure, when it is only called where it is made (below) |
| The entry of a func literal, for a global | Goes on before each call of the func literal, when it is only called where it is made (below) |
| The entry of the function, past where the pointer is loaded from a parameter, a field of one, or what one points to | Carries the caller's value, which is not known |
| The entry of the function, for a global, when it cannot go on out of it | Carries what is not known, when another path carries a store |
| The entry of the function, otherwise | Carries nothing |

A path that carries nothing gets to where the function does not know what is
at the address: the callee that returned the pointer, or a time before
another pointer was put where it is read from, may have stored there. A path
that gets back to the caller's pointer, as `b.p` for a pointer parameter `b`
is, carries what the caller passed, which has no known context:

```go
if cond {
    *b.p = b.p.With().Ctx(ctx).Logger()
}
b.p.Info().Msg("x") // the caller's Logger when cond is false: reported
```

A copy of a whole struct, such as `b := h`, puts the pointer where it is
loaded from: it is the one at the same field of what the copy loads
(`storeWalk.walkPastCopyIn`). The path goes on back from the copy, and a
store through a pointer read from that field, with the same stores reaching
it as reach the copy, is a store through the pointer (`matchLoadedSels`).
Past the copy, the path ends as it does past where the pointer is made: at
a store over what the copy loads, with the caller's value for a parameter,
past another copy, or at the entry of the function, out of a closure when
the copy loads from a variable the closure captures (see
[Pointers Read From Memory](#pointers-read-from-memory)):

```go
func() {
    b := h                            // h is a struct parameter the closure captures
    q := b.p
    if other {
        *q = l.With().Ctx(ctx).Logger()
    }
    q.Info().Msg("x")                 // the caller's Logger when other is false: reported
}()
```

After the copy, the pointer is in both structs. A load of it from either one
is followed back past the copies that put it there, to where it was read in
the end (`matchOriginAt`). Two loads are the same pointer when they get to
the same field of the same variable, with the same stores reaching it
(`matchSameOrigin`). So a store through one struct, after the copy, is a
store through the pointer read from the other. A store of another pointer in
the field, after the copy, makes the stores differ:

```go
b := h                                // h is a struct parameter
*h.p = l.With().Ctx(ctx).Logger()     // through h.p, which is b.p
b.p.Info().Msg("x")                   // not reported

b := h
h.p = other                           // h.p is another pointer from here on
*h.p = l.With().Ctx(ctx).Logger()
b.p.Info().Msg("x")                   // the caller's Logger: reported
```

For the receiver of a call, such as `p.Info()` for `p := newLoggerPtr()`, a
path that gets back to where the pointer is made carries what tracing the
pointer itself finds, as the source `Resolved.Pointer` (`storeReaching.made`):

```go
p := zerolog.Ctx(ctx)
if cond {
    *p = base.With().Ctx(ctx).Logger()
}
p.Info().Msg("x") // the logger of ctx when cond is false: not reported
```
Only the stores of the function itself are traced. When no path carries one,
the address is taken as not known to the walk, and the pointer itself is
traced. For a Phi of pointers with no store through it, the pointers it
picks are walked for instead (see [Stores That Reach a Read](#stores-that-reach-a-read)).

A pointer receiver is such a pointer too, when it is read from memory, as
`b.p` and `(*pl)` are, or when a call returns it, or it is received from a
channel or looked up in a map. `Resolver.ResolvesThrough` takes it, so the
call is the read, and a store through the same pointer before it is what the
call sees:

```go
b := box{l}
*b.p = zerolog.Ctx(ctx).With().Logger() // t1 = *&t0.p ; *t1 = ...
b.p.Info().Msg("x")                     // t2 = *&t0.p ; Info(t2): not reported

p := newLoggerPtr()
*p = base.With().Ctx(ctx).Logger()      // *t0 = ...
p.Info().Msg("x")                       // Info(t0): not reported
```

A deferred call of a method on such a pointer, or on a Phi of pointers,
takes the pointer at its `defer` statement and reads what it points to at
the returns after it. The walk goes back from each return to the statement,
as for a variable, so a store through the pointer after the statement is
what the call reads. When the pointer is made again after the statement, as
in a loop, such a store may be through the pointer of a later iteration. The
walk then goes back from the statement, and every store after it counts
too, as for a `go` statement:

```go
p := &a
if other {
    p = &b
}
defer p.Print("x")                      // reads *p at the return
*p = base.With().Ctx(ctx).Logger()      // the only store that reaches it: not reported

for i := range n {
    p := newLoggerPtr()                 // made again after the defer statement
    if i == 0 {
        defer p.Print("x")              // reported: the store below is through a later p
        continue
    }
    *p = base.With().Ctx(ctx).Logger()
}
```

A closure that reads the pointer from the variables it captures, such as
`h.m.log` for a captured struct `h`, does not see where the pointer was
stored. A path that gets to the entry of the closure goes on before each call
of it, when it is only called where it is made. There, a store through a
pointer loaded from the variable the closure binds, at the same selections, is
a store through the same pointer when the same stores reach that load and the
call (`matchAcrossClosure`). A closure that is run by a `go` or `defer`
statement, or passed on, adds nothing.

A store through a copy of that variable, made in the function, is one too.
The load the store goes through is followed back past the copies that put
the pointer there, as for two loads in one function (`matchOriginAcross`).
It must get to the same selections from the variable the closure binds, with
the same stores reaching it as reach the call (#378):

```go
b := h                            // h is a struct parameter
*b.p = l.With().Ctx(ctx).Logger() // through b.p, which is h.p at the call
func() { h.p.Info().Msg("x") }()  // not reported
```

A path that gets to the entry of the function that makes the closure, when it
is a closure too that captures the variable in turn, goes on out of it in the
same way, out to the function the variable is declared in. A closure in
between that stores to the variable, or through it to where the pointer is
read from, as `*pp = other` does, may change the pointer. A path back from
the call stops at such a store, since before it another pointer may be there,
and one that gets to the entry of that closure carries a value that is not
known. A store through the pointer itself, as `**pp = l` or `*b.p = l` does,
leaves the pointer as it is (`storesThrough`, `storeGoesThrough`).

In the function the variable is declared in, one store of the whole variable
may reach the call: the copy SSA makes of a parameter the closure captures,
or `b := other`. The closure then reads the pointer the copy took
(`storeCopiedTo`, `walkPastCopy`). A store through a pointer read from the
value copied, or, for a struct, from the same field of where it was loaded
from, is a store through the same pointer, before the copy or after it
(`matchCopiedLoad`). A store of another pointer there, or over where the
struct was loaded from before it was loaded, or inside it on the way to the
pointer, as `other.p = l` before `b := *other`, stops a path. A path that gets
to the entry of the function, or to such a store of a parameter, carries the
caller's value:

```go
*other.p = zerolog.Ctx(ctx).With().Logger() // a store through the pointer b copies
b := other
func() { b.p.Info().Msg("x") }()            // not reported

if cond {
    *h.p = h.p.With().Ctx(ctx).Logger()     // h is a struct parameter
}
func() { h.p.Info().Msg("x") }()            // the caller's Logger when cond is false: reported
```

When the copy is made in a closure, from a variable that closure captures,
as `b := *other` in a func literal does, a path that gets to the entry of
that closure goes on out of it in the same way, through the variable the
value copied is read from (#339):

```go
func() {
    b := *other                    // other is a pointer parameter
    if cond {
        *b.p = b.p.With().Ctx(ctx).Logger()
    }
    func() { b.p.Info().Msg("x") }() // the caller's Logger when cond is false: reported
}()
```

A copy found further out, after the walk went past one, is gone past in
the same way. It must be the one store of a whole struct or array that
reaches the call, loaded from memory (`walkPastCopyFrom`). The walk goes
back from the call to the copy, then on past it as for a copy made where
the pointer is read. So a chain of copies, one in each closure, leads out
to the caller's struct (#368):

```go
func() {
    a := h                         // h is a struct parameter
    func() {
        b := a
        q := b.p
        if other {
            *q = l.With().Ctx(ctx).Logger()
        }
        q.Info().Msg("x")          // the caller's Logger when other is false: reported
    }()
}()
```

When no such copy is found, a path that gets to the entry of the function
the variable is declared in carries the caller's value when the variable
only holds a parameter (`storeHoldsCallerParam`). A struct or array
parameter whose fields or elements are only loaded holds one value too:

```go
func() {
    b := arr[0]                       // arr is an array parameter the closure captures
    q := b.p
    if other {
        *q = l.With().Ctx(ctx).Logger()
    }
    q.Info().Msg("x")                 // the caller's Logger when other is false: reported
}()
```

```go
(*pp).log = zerolog.Ctx(ctx).With().Logger()
func() {
    func() { (*pp).log.Info().Msg("x") }() // not reported
}()
```

```go
h.m.log = zerolog.Ctx(ctx).With().Logger() // t2 = *&t0.m ; *&t2.log = ...
func() { h.m.log.Info().Msg("x") }()       // t1 = *&h.m ; Info(&t1.log): not reported
```

A store of another pointer where the pointer is loaded from, between the
load and the read, does not stop a path: the pointer read is the one loaded.

```go
p := newMonitor()
p.log = zerolog.Ctx(ctx).With().Logger() // the only store that reaches the read
p.log.Info().Msg("x")                    // not reported
p.log = logger                           // after the read
```

A global can be changed anywhere, by another goroutine too, so what a load of
it read is not known either. An update of a global, which builds on such a
load, is left out, and the path goes on past it. So is one that builds on a
copy of it in a local variable, such as the temporary of a composite literal:

```go
globalHolder.log = globalHolder.log.With().Ctx(ctx).Logger() // left out
globalHolder.log.Info().Msg("x")                             // reported

globalHolder.log = (&holder{globalHolder.log}).log.With().Ctx(ctx).Logger() // left out too
```

A func literal reads a global as the function that calls it left it. A path
that gets to the entry of the func literal goes on before each call of it,
when it is only called where it is made, and on out of the function that
calls it in the same way (`walkGlobalOut`). A func literal that is run by a
`go` or `defer` statement, or passed on, adds nothing:

```go
globalHolder.log = zerolog.Ctx(ctx).With().Logger() // reaches the read
func() { globalHolder.log.Info().Msg("x") }()       // not reported
```

A path that gets to the entry of a declared function, or of a func literal it
cannot go on out of, reads the global as it was there, which is not known.
When another path carries a store, that path carries what is not known, and
the read is reported (#340). When none does, the global itself is traced, as
for any pointer with no store found:

```go
if cond {
    globalHolder.log = zerolog.Ctx(ctx).With().Logger()
}
globalHolder.log.Info().Msg("x") // the global as it was when cond is false: reported
```

#### Address Matching

Addresses are compared structurally, not by identity: SSA emits a fresh
`FieldAddr`/`IndexAddr` for every access, so the write and read halves of a
nested access (`h.inner.event`) never share a value. `addressesMatch`
compares each selection with `sel.same`, from the outermost in, and takes an
instruction for the same as itself. So an element at a variable index matches
only through the same `IndexAddr` instruction. The walk of stores does not use
it for an element; it uses `Place.covers`. Under the selections, two
loads of the same address, or two fields of the same struct value, match
when the same stores reach them.

#### Aggregate Copies

A composite literal is built in a temporary that is then copied into the
destination as a single value, so no store ever names the destination field:

```
t0 = local eventHolder (h)
t1 = local eventHolder (complit)
t2 = &t1.event
*t2 = v            // field initialized on the temporary
t5 = *t1
*t0 = t5           // whole struct copied into h
t6 = &t0.event     // the address we want the value of
```

When the walk back from a read meets a store of the whole root, or of a
place the path starts with, `storeWalk.copied` follows the copy back to the
temporary, and walks on from the load of it with the rest of the path.
The copy is followed the same way when the root is a pointer that is not in a
variable, and so is a copy from one. Both shapes are handled, since whether
the compiler emits the temporary depends on the x/tools version.

A copy from a variable that a closure captures is followed too. Each walk
that reaches the entry of the closure adds its variable to the result, so
both variables are traced here:

```go
func() {
    if cond {
        g = h          // a copy of h, which the closure captures
    }
    g.l.Info().Msg("x") // reads h.l or g.l: both must be traced
}()
```

### The Library Model

`ssaflow` knows SSA and `go/types`, not zerolog. Two facts about zerolog
change what a read sees, and the signatures do not tell them. `ssaflow.Model`
asks for them, and `zerologapi.Model` answers:

| Method | Asked by | zerolog's answer |
|--------|----------|------------------|
| `IsHandle(ptr)` | `Resolver.ResolvesThrough`: does a read go through this pointer to what is stored there? | `*zerolog.Event`: an event is the value itself, not a variable it is read from |
| `LeavesReceiver(fn)` | `storeReadsOf`, for every read of an address: is a call on it a read? | `KindInPlaceUpdate`, as `Logger.UpdateContext` is: it changes the fields of the Logger but not its context |

## Terminator Detection

Event chain terminators are detected by:

1. Receiver is `*zerolog.Event`
2. Method returns void

```go
// All terminators (void methods on Event)
event.Msg("...")
event.Msgf("...", args)
event.MsgFunc(func() string { ... })
event.Send()
```

## Directives

`internal/directive` reads comments the way mpyw/declscope and mpyw/errlogreturn do:

1. A trailing `// ...` is a reason. The comment is cut at the first `//` after the leading one, then parsed with `go/ast.ParseDirective`. So `//zerologlintctx:ignore//reason` is a bare ignore.
2. Only `//zerologlintctx:name [args]` is a directive. Another comment that starts with `zerologlintctx:` is malformed.
3. `ignore` is the only name. Any other name, such as `ignre` or `ignore-reason`, is an unknown directive. `go/ast` takes the name up to the first space, so these parse as directives and would otherwise do nothing without a report.
4. `ignore` takes no argument. A reason after ` - ` is kept for compatibility. Other text, such as `//zerologlintctx:ignore intentionally detached`, is reported.

An ignore reaches the line it is on. An ignore on a line of its own also reaches the line below; one at the end of a line of code does not. A report sits at the `(` of the reported call, so a chain that spans several lines is also reached from the line where its call expression starts. So an ignore at the end of the first line of a chain reaches the whole chain. `directive.Scan` records that start for every call, and whether each ignore follows code on its line, from the file's AST.

None of these reported comments silences anything (#60). Guessing what was meant would silence a report nobody asked to silence.

## Known Limitations

This is the one list of known limitations. Each row has a `// LIMITATION`
fixture under `testdata/src/zerolog/`, tagged `// LIMITATION(#n)` where an
issue tracks the case.

A false positive is a report on code that passes the context. A false
negative is a missed report.

### False positives

| Limitation | What happens | Fixture |
|------------|--------------|---------|
| Helper function returns | An event or Logger a declared function returns is not traced into it. An IIFE and its arguments are | `iife` |
| Channels | An event, a Logger or a `*Logger` received from a channel is not traced to what was sent. A store through a `*Logger` after it is received is still seen | `memory` |
| `sync.Pool` | An event from `Pool.Get` is not traced to the `New` function | `memory` |
| Slice literals and map elements | An element of a slice literal, or a value looked up in a map, is not traced to what was put there. An event or a Logger with `.Ctx(ctx)` is still reported. A store at an index, such as `es[0] = e`, is followed | `memory` |
| Elements at an index computed in a loop | A store at the same index, on the same iteration, is not taken to write the element. A store without `.Ctx(ctx)` on an earlier iteration may still be what the read sees. So may the caller's value in a slice parameter | `memory` |
| A closure both called and deferred | It runs only at its calls and at the return, but is read as a closure that escapes, as one started with `go` is. What reaches where it is made counts, and so does every store after that, such as one before `g()` that the other runs never see | `closures` |
| Stores by a closure | A store by a closure to a variable it captures, or through a pointer it captures, is not seen by a read after the closure is called. The read sees the value from before the call. This also misses reports (see False negatives) | `closures` |
| Stores by a function (#115) | A store by a function that is passed an address, such as `setCtx(ctx, &l, base)` that stores a Logger with `.Ctx(ctx)` there, is not seen. The read sees the value from before the call. This is the mirror of "Writes through another reference" (see False negatives) | `memory` |
| In-place `Ctx` through another reference (#139) | `e.Ctx(ctx)` with its result unused is not seen by a terminator in a closure that captures `e`. Nor is it seen in a func literal `e` is passed to | `inplace` |
| Pointers picked on many branches | A pointer that a Phi picks out of more than 16 (`storePickedMax`) is not followed | `memory` |
| A method value assigned twice, in a closure | A closure that loads a method value from a variable assigned more than once does not know which method it calls. Nor does one that loads a method value another closure stored | `methods` |
| A pointer read in a closure that is not only called | A closure may read a pointer from a captured variable, such as `h.m` or `*pp`, or the field of a global. The pointer is followed out of the closure only when the closure is only called where it is made. One run by a `go` or `defer` statement, or passed on, does not see a store through the pointer before it | `closures`, `memory` |
| A Phi in a field that may hold another pointer | A store through a Phi of pointers is seen through a struct field only when the field holds the Phi alone. After `h.p = &c` on a branch, the store is not seen on the other branch either | `phi` |
| A pointer made again in a loop, with a `defer` | A deferred call on a pointer made on each iteration, such as `p := newLoggerPtr()`, is read as for a `go` statement. So what the pointer points to before the `defer` statement is still seen. A store with `.Ctx(ctx)` through it after the statement, on the same iteration, does not hide that | `phi` |
| A struct loaded through a pointer a call returns | The struct is not followed, so each read of the event in it is an event of its own | `phi` |
| `Context.CreateDict` | Tracing does not follow the dict back to the Context. A dict that carries the context from `Context.Ctx` is taken to have none | `logger` |
| An IIFE with an unreachable return | Every return of the func literal is checked, even one that cannot run | `iife` |
| A pointer put in a field, with a call after it (#390) | A store through a pointer read back from a field may not be followed. That is so when a call, a `go` or `defer` statement, or a store through another pointer may run first. It counts from where the pointer is put in the field to where the field is read. For a second load of the pointer from memory, such as `m.f` read again, it also counts from the first load to the second. That includes the calls that make the value stored | `memory` |
| A loop with a counter of one run (#391) | `for i := 0; i < 1; i++` always runs once, but its check is on a Phi of the counter, which is not folded. An in-place `e.Ctx(ctx)` in it is taken to be skipped. `for range 1` is folded (see [Branches on Constants](#branches-on-constants)) | `inplace` |
| A fresh `Ctx` call on an event made again (#446) | An edge of a Phi with context of its own carries the event when a fresh `Ctx` call that can run on it can run before the terminator. In a loop, that includes one on the event of an earlier iteration, which a `continue` takes back to where the event is made again. The path then needs a `Ctx` call before the event is made | `inplace` |
| A deferred Phi out of a branch (#448) | A `Ctx` call on the root of a Phi counts for the Phi only where the Phi's block dominates the call. When the Phi is deferred in a branch, a call on its root after the branch does not count, though the Phi is its root on every run that defers it | `inplace` |
| A nil check through a chain | A `Ctx` call in place on a value that may be nil counts under a nil check on the receiver itself (#447). A check of a value the receiver is a chain call on, such as `if e != nil { e.Str("k", "v").Ctx(ctx) }`, does not narrow it, and neither does a check of a value read again from memory | `inplace` |
| Related branch conditions (#430) | The walks do not know the branch conditions, so they take paths that no run takes. Such a path is through two branches whose conditions exclude each other, such as `if !c` and `if c`, or `i == 0` and `i == 1` in one iteration. A fresh `Ctx` call on it is taken to run before the terminator, or after the `defer` | `freshctx`, `deferred` |

### False negatives

| Limitation | What happens | Fixture |
|------------|--------------|---------|
| Events logged in another function | An event passed to a method or function that logs it is not checked there | `memory` |
| A Logger used as `io.Writer` | A call through `io.Writer`, such as `fmt.Fprint(l, "x")`, is not checked | `directlog` |
| An event used through an interface | A call of a method through an interface the event is assigned to, such as `w.Msg("x")` for `var w interface{ Msg(string) } = log.Info()`, is not checked | `variables` |
| Events made in a loop | A value can hold the event of the latest run of a call on one path, and of an earlier run on another. A `Ctx` call on it counts for the latest run on both paths | `inplace` |
| Events stored back | A `Ctx` call on a read from memory that can see several events counts for each of them that the terminator's receiver can be. It counts even where a path stores one of those events back over another after the call, or where the read sees nil. A fresh one on such a read counts only when it can see one event. So does a fresh one for a receiver read from memory, until the walk passes the store of what it reads, unless the read sees one Phi stored before it | `inplace` |
| The caller's event copied over | A `Ctx` call on the caller's event at a place counts at later reads of the place. It counts even when another value of the caller's is copied over it in between | `inplace` |
| Panics | A deferred call, or a deferred closure that reads a variable it captures, is checked at the returns after its `defer` statement. It is not checked at the points where a panic could run it | `deferred` |
| Writes through another reference (#115) | A write through a pointer passed to a function is not seen. Nor is one through another slice of the same array, or another pointer parameter. Nor is a store to a variable that a Phi of pointers may point to, made after a store through the Phi, such as `*p = l; a = base` for `p` that is `&a` or `&b`. The value stored before it is taken as the one read | `memory`, `phi` |
| Fresh contexts in a func literal | A fresh context given to `Ctx` in a func literal called in place does not replace the context the event had | `freshctx` |
| Fresh in-place `Ctx` through another reference | `e.Ctx(context.Background())` with its result unused is not seen by a terminator in a closure that captures `e`. Nor is it seen in a func literal `e` is passed to. The event keeps the context it had. This is the mirror of #139 | `freshctx` |
| Fresh contexts on another run | A fresh `Ctx` call on an event made in a loop counts only for a value that holds the latest run. It is not seen for the event kept from the last iteration | `freshctx` |
| A pointer in a field | A pointer read from a field of a struct, such as `*h.p`, is not followed to a fresh context it points to. One read from a variable is | `freshctx` |
| An address given more than once | A variable may hold a fresh context and have its address given to a func literal more than once, such as `f(&bg)` on two branches. Then the context is not taken as fresh. Given once, it is | `freshctx` |
| Stores by a closure | The mirror of the false positive row: a store without `.Ctx(ctx)` by a closure, such as `func() { *p = base }()` or `func() { l = base }()`, is not seen by a read after the call. The read sees the value from before the call, which may have the context | `closures` |

## Testing

Uses `analysistest` with `// want` comments:

```go
func bad(ctx context.Context, log zerolog.Logger) {
    log.Info().Msg("test") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func good(ctx context.Context, log zerolog.Logger) {
    log.Info().Ctx(ctx).Msg("test") // OK
}
```

### Oracle

`TestOracle` (`oracle_test.go`, build tag `oracle`) gives the analyzer a ground truth that does not come from the Lean model. It runs generated programs on zerolog, and records at each terminator whether the event logged carries the context of the run.

| Part | What it does |
|---|---|
| Programs | `genProgram` with the seeds of `TestProgramAgreesWithLean`, one shape for each of its subtests, two shapes that mix its options, and `inPlaceProgram`, the generator of `TestCtxInPlaceAgreesWithLean` |
| Inputs | Every combination of `c0`, `c1`, `c2`, a loop count of 1 to 3, `n` from 0 to 3, and for the memory shape `m` from 0 to 2 and a `q` that holds nothing, or events and a Logger with or without the context |
| Hook | `testdata/oracle/rec`. Each Logger the program makes logs through it. It reads `Event.GetCtx()` for a key that only the context of the run has |
| Context of the run | Holds a Logger that carries it, as `zerologapi.SourceStored` takes a Logger from `zerolog.Ctx(ctx)` to do. The global logger and `zerolog.DefaultContextLogger` log without it |
| Build | Each shape is one module, with each program a package of its own, built once and run by one binary |

The program is changed line for line, so that a run is finite and each terminator can be told apart:

- A terminator becomes `Msg("<package>:<line>")`, and `Send()` becomes `Msg` too. A deferred call runs at another line, so the hook reads the site from the message.
- `for c {` becomes `for i := 0; c && i < loops; i++ {`, since a loop on a parameter would never end.
- `zerolog.New(w)` becomes `zerolog.New(w).Hook(oracleHook)`.
- The copy of zerolog the programs build with has a `putEvent` that does nothing. zerolog resets an event once it is sent and puts it back in a pool. A later terminator on it then logs nothing, or logs the event a later call took from the pool, and a chain call on it panics. The analyzer reads an event as a value that keeps its context, and the programs send an event more than once.

The runs are a sample of the paths, so the result has limits:

- A goroutine runs after the function returns, on one thread. Other interleavings are not run.
- A closure that is stored or passed to `run` runs once after the function returns, if it is the last one stored.
- A false report is a report where no run lost the context. Another input could lose it, so the count is an upper bound.
- A terminator that no run logs, because its event is nil or its level is off on every path, says nothing about the analyzer.

Two more tests run programs on zerolog the same way:

- `TestIssuesOnOracle` (`oracle_issues_test.go`) has the small programs that issues about `Ctx` in place found. Each says whether a run loses the context, and zerolog and the analyzer must both agree.
- `TestModelRunsAgreeWithZerolog` (`model_runs_test.go`, build tags `leanmodel` and `oracle`) holds the runs of the Lean model to those of zerolog, on generated programs with `Ctx` in place and no loop.

### Test Organization

```
testdata/src/zerolog/      # One package per topic, each its own subtest of TestZerolog
├── alias/       # zerolog/context types reached through aliases and defined types
├── api/         # Event API: levels, fields, terminators, MsgFunc, Enabled, Discard
├── basic/       # Simple good/bad cases, global logger
├── closures/    # Closures, nested func literals, goroutines, captured variables
├── ctxname/     # Which context is in scope: several, named _, shadowed, pointer, type parameter
├── deferred/    # Deferred terminators and deferred closures
├── directive/   # Ignore directives and directive problems
├── directlog/   # Print, Printf, Println, Write on a logger
├── freshctx/    # context.Background() or TODO() in place of the context in scope
├── go127/       # Go 1.27 syntax (promoted field keys, generic methods)
├── iife/        # IIFE, func literals called through a variable, helpers
├── inplace/     # Event.Ctx with its result unused, Logger.UpdateContext
├── logger/      # Logger transformations: With().Logger(), Level, Output, New, Nop, Ctx
├── memory/      # Struct fields, embedded fields, pointers, arrays, slices, maps, channels
├── methods/     # Method values and method expressions in the chain
├── phi/         # Branches, switches, loops, goto, select, pointers picked on a branch
├── stores/      # Which stores to a variable in memory reach a read
└── variables/   # Local variables: reassignment, shadowing, interfaces, results
```
