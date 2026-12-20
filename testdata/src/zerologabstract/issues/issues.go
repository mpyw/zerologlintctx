// Package issues holds the shapes of the open issues the redesign
// (#454) is for, as the abstract interpretation behind -abstract
// judges them. The current analyzer judges several of them the
// other way; that is the point of the fixture, so it is not under
// testdata/src/zerolog, where TestZerolog runs the current analyzer.
package issues

import (
	"context"
	"regexp"
	"sync"

	"github.com/rs/zerolog"
	"github.com/rs/zerolog/log"
)

// ===== #431: a fresh Ctx call on a Phi that is one edge of the receiver =====

func issue431(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer e.Msg("431 deferred") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(context.Background())
}

func issue431NoDefer(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	e.Msg("431") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== #438: a fresh Ctx call on a Phi that takes the receiver as an edge =====

func issue438(ctx context.Context, log zerolog.Logger, a, b bool) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	f := log.Error().Ctx(ctx)
	if b {
		f = e
	}
	f.Ctx(context.Background())
	e.Msg("438") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== #441: an event passed through a func literal =====

func issue441Recursive(ctx context.Context, logger zerolog.Logger) {
	var f func(e *zerolog.Event, n int) *zerolog.Event
	f = func(e *zerolog.Event, n int) *zerolog.Event {
		if n == 0 {
			return e
		}
		return f(e, n-1)
	}
	f(logger.Info().Ctx(ctx), 3).Msg("441 recursive") // OK
}

func issue441Nested(ctx context.Context, logger zerolog.Logger) {
	inner := func(e *zerolog.Event) *zerolog.Event { return e }
	outer := func(e *zerolog.Event) *zerolog.Event { return inner(e) }
	outer(logger.Info().Ctx(ctx)).Msg("441 nested") // OK
}

func issue441PhiReturn(ctx context.Context, logger zerolog.Logger, c bool) {
	f := func(e *zerolog.Event) *zerolog.Event {
		x := e
		if c {
			x = e.Str("k", "v")
		}
		return x
	}
	f(logger.Info().Ctx(ctx)).Msg("441 phi") // OK
}

type issue441Holder struct{ e *zerolog.Event }

func issue441StructReturn(ctx context.Context, logger zerolog.Logger) {
	f := func(e *zerolog.Event) *zerolog.Event {
		h := issue441Holder{e}
		return h.e
	}
	for range 2 {
		f(logger.Info().Ctx(ctx)).Msg("441 struct") // OK
	}
}

// The same literals with a plain event still report.
func issue441Plain(ctx context.Context, logger zerolog.Logger) {
	f := func(e *zerolog.Event) *zerolog.Event { return e }
	f(logger.Info()).Msg("441 plain") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== #442: a Ctx call in place on a Phi with a nil or Discard edge =====

// T69: when c is false, d is e, and the fresh Ctx replaces its context.
func issue442T69(ctx context.Context, l zerolog.Logger, c bool) {
	e := l.Info().Ctx(ctx)
	d := e
	if c {
		d = e.Discard()
	}
	d.Ctx(context.Background())
	e.Msg("442 T69") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// S67: when c is true, Discard disabled e; when c is false, d is e
// and gets ctx. The domain keeps no correlation between the nil
// token of d and the disabled provenance of e, so this still
// reports: #442 is closed except for this shape.
func issue442S67(ctx context.Context, l zerolog.Logger, c bool) {
	e := l.Info()
	d := e
	if c {
		d = e.Discard()
	}
	d.Ctx(ctx)
	e.Msg("442 S67") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// T68: the nil version of T69.
func issue442NilFresh(ctx context.Context, l zerolog.Logger, c bool) {
	e := l.Info().Ctx(ctx)
	var d *zerolog.Event
	if c {
		d = e
	}
	d.Ctx(context.Background())
	e.Msg("442 nil fresh") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// T71: T69 with Discard on another event.
func issue442DiscardOther(ctx context.Context, l zerolog.Logger, c bool) {
	e := l.Info().Ctx(ctx)
	d := e
	if c {
		d = l.Warn().Discard()
	}
	d.Ctx(context.Background())
	e.Msg("442 discard other") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// T72: a Discard result or e, given ctx; e may never get it.
func issue442DiscardOrEvent(ctx context.Context, l zerolog.Logger, c bool) {
	e := l.Info()
	d := e
	if c {
		d = l.Warn().Discard()
	}
	d.Ctx(ctx)
	e.Msg("442 discard or event") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== #446: a fresh Ctx call that cannot reach the terminator =====

func issue446Returns(ctx context.Context, log zerolog.Logger, c, d bool) {
	lc := log.With().Ctx(ctx).Logger()
	e := lc.Info()
	if d {
		e.Ctx(context.Background()).Msg("detached") // want `zerolog call chain missing .Ctx\(ctx\)`
		return
	}
	r := e
	if c {
		w := log.Warn()
		w.Ctx(ctx)
		r = w
	}
	r.Msg("446 returns") // OK
}

func issue446After(ctx context.Context, log zerolog.Logger, c, d bool) {
	lc := log.With().Ctx(ctx).Logger()
	e := lc.Info()
	r := e
	if c {
		w := log.Warn()
		w.Ctx(ctx)
		r = w
	}
	if d {
		r.Msg("446 after") // OK
		return
	}
	e.Ctx(context.Background()).Msg("bg") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== #447: a Ctx call in place under a nil check =====

func issue447Check(ctx context.Context, log zerolog.Logger, c bool) {
	o := log.Info()
	var e *zerolog.Event
	if c {
		e = o
	}
	if e != nil {
		e.Ctx(ctx)
		o.Msg("447 check") // OK
	}
}

func issue447Return(ctx context.Context, log zerolog.Logger, c bool) {
	o := log.Info()
	var e *zerolog.Event
	if c {
		e = o
	}
	if e == nil {
		return
	}
	e.Ctx(ctx)
	o.Msg("447 return") // OK
}

// Without the check, the report is right.
func issue447NoCheck(ctx context.Context, log zerolog.Logger, c bool) {
	o := log.Info()
	var e *zerolog.Event
	if c {
		e = o
	}
	e.Ctx(ctx)
	o.Msg("447 no check") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== #448: a Ctx call in place on another variable holding the same event =====

func issue448Chain(ctx context.Context, log zerolog.Logger, d bool) {
	p := log.Info()
	q := p
	if d {
		q = p.Str("k", "v")
	}
	q.Ctx(ctx)
	p.Msg("448 chain") // OK
}

// The second shape of #448: t is a chain taken from e before the
// join, so whichever event e is, t is that event and gets ctx.
// The must-write fact guarded by the token set t and e share
// is what the verdict on e reads.
func issue448TakenBeforeJoin(ctx context.Context, log zerolog.Logger, c, d bool) {
	e := log.Info()
	if c {
		e = log.Warn()
	}
	t := e.Str("k", "v")
	if d {
		e = e.Int("n", 1)
	}
	t.Ctx(ctx)
	e.Msg("448 taken") // OK
}

// ===== #453: a field written through another pointer that may be equal =====

type issue453Box struct{ e *zerolog.Event }

func issue453(ctx context.Context, l zerolog.Logger, p, q *issue453Box) {
	for range 2 {
		p.e = l.Info().Ctx(ctx)
		q.e = l.Info()
		p.e.Msg("453") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

func issue453NoLoop(ctx context.Context, l zerolog.Logger, p, q *issue453Box) {
	p.e = l.Info().Ctx(ctx)
	q.e = l.Info()
	p.e.Msg("453 no loop") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== Step 4: one unknown object per origin, may-alias weak writes =====

// A store through a pointer parameter, read back through the same
// pointer, is silent: the store is strong on its own cell.
func step4SamePointer(ctx context.Context, p *zerolog.Logger) {
	*p = p.With().Ctx(ctx).Logger()
	p.Info().Msg("same pointer") // OK
}

// The same store through another pointer that may alias it is a
// weak write into the cell read here, so this reports.
func step4OtherPointer(ctx context.Context, p, q *zerolog.Logger, log zerolog.Logger) {
	*p = p.With().Ctx(ctx).Logger()
	*q = log
	p.Info().Msg("other pointer") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// A fresh Ctx in place through one pointer parameter weak-writes
// the provenance of the may-alias event through the other.
func step4FreshCtxOtherPointer(ctx context.Context, p, q **zerolog.Event) {
	(*p).Ctx(ctx)
	(*q).Ctx(context.Background())
	(*p).Msg("fresh through other") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== Step 5: a single-value type assertion is the value itself =====

// The asserted event is the event boxed in the interface, with
// the context it was given.
func step5AssertWithCtx(ctx context.Context, log zerolog.Logger) {
	var i interface{} = log.Info().Ctx(ctx)
	e := i.(*zerolog.Event)
	e.Msg("assert with ctx") // OK
}

func step5AssertWithoutCtx(ctx context.Context, log zerolog.Logger) {
	var i interface{} = log.Info()
	e := i.(*zerolog.Event)
	e.Msg("assert without ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== Step 5: sync.Pool is a cell, its New a summary =====

// Get reads what Put stored and what New makes; both carry the
// context here.
func step5PoolWithCtx(ctx context.Context, log zerolog.Logger) {
	pool := &sync.Pool{New: func() interface{} { return log.Info().Ctx(ctx) }}
	e := pool.Get().(*zerolog.Event)
	e.Msg("pool with ctx") // OK
}

func step5PoolWithoutCtx(ctx context.Context, log zerolog.Logger) {
	pool := &sync.Pool{New: func() interface{} { return log.Info() }}
	e := pool.Get().(*zerolog.Event)
	e.Msg("pool without ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== Corpus: a nil check on an unknown value keeps both edges =====

// An unknown object may be nil although its value holds no nil
// token: the edge past an error check is reachable, and the field
// Logger logged there without Ctx reports. Taking that edge for
// unreachable silenced most of the corpus current-only diff.
type corpusService struct {
	log zerolog.Logger
}

func corpusErrCheck(ctx context.Context, s *corpusService, err error) error {
	if err != nil {
		return err
	}
	s.log.Info().Msg("after err check") // want `zerolog call chain missing .Ctx\(ctx\)`
	return nil
}

func corpusNilCheck(ctx context.Context, s *corpusService, p *int) {
	if p == nil {
		s.log.Info().Msg("p is nil") // want `zerolog call chain missing .Ctx\(ctx\)`
		return
	}
	s.log.Info().Msg("p is not nil") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// A known object cannot be nil: the edge where it is nil is
// unreachable, and nothing there reports.
func corpusKnownNotNil(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	if e == nil {
		log.Info().Msg("unreachable")
		return
	}
	e.Msg("known") // OK
}

// ===== Corpus: a global field replaced, read back =====

// A Logger is a value: storing a copy with ctx in a global field
// and reading it back is silent, on both branches and in place.
// Havoc of the store joining unknown into the stored copy, and
// every unseen call counting the global as reached and concurrent,
// each made this report.
var corpusGlobalHolder corpusService

var corpusGlobalHolder2 corpusService

var corpusGlobalHolder3 corpusService

func corpusGlobalBothBranches(ctx context.Context, l zerolog.Logger, cond bool) {
	if cond {
		corpusGlobalHolder.log = l.With().Ctx(ctx).Logger()
	} else {
		corpusGlobalHolder.log = zerolog.Ctx(ctx).With().Logger()
	}
	corpusGlobalHolder.log.Info().Msg("global, both branches") // OK
}

func corpusGlobalReplaced(ctx context.Context) {
	corpusGlobalHolder2.log = zerolog.Ctx(ctx).With().Logger()
	corpusGlobalHolder2.log.Info().Msg("global, replaced") // OK
}

// A goroutine that stores to the global may write between the
// store and the read, so the read reports.
func corpusGlobalGoroutineWriter(ctx context.Context, l zerolog.Logger) {
	go func() { corpusGlobalHolder3.log = l }()
	corpusGlobalHolder3.log = zerolog.Ctx(ctx).With().Logger()
	corpusGlobalHolder3.log.Info().Msg("global, goroutine writer") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// A context stored in a global is other, not fresh.
var corpusGlobalContext context.Context

func corpusGlobalFreshContext(ctx context.Context, log zerolog.Logger) {
	corpusGlobalContext = context.Background()
	log.Info().Ctx(corpusGlobalContext).Msg("global context") // OK
}

// ===== Corpus: must-write facts across a closure =====

// A global field stored before an IIFE is what the literal reads:
// the fact crosses into the entry.
var corpusGlobalHolder4 corpusService

func corpusGlobalReadInIIFE(ctx context.Context) {
	corpusGlobalHolder4.log = zerolog.Ctx(ctx).With().Logger()
	func() { corpusGlobalHolder4.log.Info().Msg("global, in IIFE") }() // OK
}

// The same read of a plain Logger reports.
var corpusGlobalHolder5 corpusService

func corpusGlobalPlainReadInIIFE(ctx context.Context, l zerolog.Logger) {
	corpusGlobalHolder5.log = l
	func() { corpusGlobalHolder5.log.Info().Msg("global plain, in IIFE") }() // want `zerolog call chain missing .Ctx\(ctx\)`
}

// The holder a nested literal writes through is the holder its
// maker reads after the call: a free variable's identity is the
// identity of the value it captures.
func corpusNestedIIFEInPlace(ctx context.Context, h *issue441Holder) {
	func() {
		func() { h.e.Ctx(ctx) }()
	}()
	h.e.Msg("nested IIFE") // OK
}

// A fact carried into a callee that does not write is not
// installed at another call: the plain store before the second
// call is what the read after it sees.
var corpusGlobalHolder6 corpusService

func corpusNoWriteHelper() {}

func corpusGlobalCtxThenHelper(ctx context.Context) {
	corpusGlobalHolder6.log = zerolog.Ctx(ctx).With().Logger()
	corpusNoWriteHelper()
}

func corpusGlobalPlainThenHelper(ctx context.Context, l zerolog.Logger) {
	corpusGlobalHolder6.log = l
	corpusNoWriteHelper()
	corpusGlobalHolder6.log.Info().Msg("global plain, after helper") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// A concrete error pointer is an irrelevant type and holds no
// token, but boxed in error it is what the caller's nil check
// reads: joining the empty value with the nil return made the
// error branch unreachable, and the log there silent (topaz
// parseAuthHeader).
type corpusError struct{}

func (e *corpusError) Error() string { return "corpus" }

func corpusParse(cond bool) error {
	if cond {
		return &corpusError{}
	}
	return nil
}

func corpusBoxedError(ctx context.Context, log zerolog.Logger, cond bool) {
	if err := corpusParse(cond); err != nil {
		log.Info().Err(err).Msg("boxed error") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

// A method of another package, called through its wrapper, is an
// unseen call: applying a summary that is never built gave a
// bottom result, and the branch on it was unreachable.
var corpusRegexp = regexp.MustCompile("x")

func corpusExternalMethod(ctx context.Context, log zerolog.Logger, cond bool) {
	var v any
	if cond {
		v = corpusRegexp.Copy()
	}
	if v != nil {
		log.Info().Msg("external method") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

// A terminator on an event from the global logger is judged: the
// SSA builder makes the Event methods on demand, and taking them
// for synthetic wrappers made the call unseen.
func corpusGlobalLog(ctx context.Context, err error) {
	log.Debug().Err(err).Msg("global log") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func corpusExternalBoundMethod(ctx context.Context, log zerolog.Logger, cond bool) {
	copyRegexp := corpusRegexp.Copy
	var v any
	if cond {
		v = copyRegexp()
	}
	if v != nil {
		log.Info().Msg("external bound method") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

// A Phi of pointers put in a field is the pointer read back from
// the field, whichever derivation the read takes: the field
// extracted from the loaded struct and the load of the field's
// address hold one must-write identity, so a store through the
// Phi is the write the read through the field reads. This was
// the largest false-positive group in memory, phi and inplace.
type reviewLoggerPtrBox struct{ p *zerolog.Logger }

func reviewPickedPointerInFieldStoredThrough(ctx context.Context, base zerolog.Logger, other bool) {
	a := base
	b := base
	p := &a
	if other {
		p = &b
	}
	h := reviewLoggerPtrBox{p}
	*p = base.With().Ctx(ctx).Logger()
	h.p.Print("picked, put in a field, stored through") // OK
}

func reviewPickedPointerInFieldStoredWithoutCtx(ctx context.Context, base zerolog.Logger, other bool) {
	a := base.With().Ctx(ctx).Logger()
	b := base.With().Ctx(ctx).Logger()
	p := &a
	if other {
		p = &b
	}
	h := reviewLoggerPtrBox{p}
	*p = base
	h.p.Print("picked, put in a field, stored through without ctx") // want `zerolog direct logging bypasses context; use Event chain with .Ctx\(ctx\)`
}

// A place alias names the cells of the place and of the place
// its value was read from, and a write to either drops it: a
// helper that resets the field the pointer was read from
// breaks the alias, and one that writes nothing does not. The
// current analyzer reports both, taking any call to mutate.
type reviewLoggerPtrField struct{ f *zerolog.Logger }

func reviewResetField(m *reviewLoggerPtrField, o *zerolog.Logger) { m.f = o }

func reviewFieldPointerResetByHelper(ctx context.Context, m *reviewLoggerPtrField, o *zerolog.Logger, log zerolog.Logger) {
	*m.f = log
	h := reviewLoggerPtrBox{p: m.f}
	reviewResetField(m, o)
	*h.p = log.With().Ctx(ctx).Logger()
	m.f.Info().Msg("a helper resets m.f") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func reviewNoWriteField(*reviewLoggerPtrField) {}

func reviewFieldPointerKeptByHelper(ctx context.Context, m *reviewLoggerPtrField, log zerolog.Logger) {
	*m.f = log
	h := reviewLoggerPtrBox{p: m.f}
	reviewNoWriteField(m)
	*h.p = log.With().Ctx(ctx).Logger()
	m.f.Info().Msg("a helper writes nothing") // OK
}
