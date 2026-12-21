// Package freshctx covers fresh contexts (context.Background, context.TODO) given
// in place of the context in scope.
package freshctx

import (
	"context"

	"github.com/rs/zerolog"
	"github.com/rs/zerolog/log"
)

// ===== FRESH CONTEXTS =====

// A fresh context.Background() or TODO() carries nothing of the caller's, so
// a Ctx call given one does not count while a context is in scope (#197).

func badEventCtxBackground(ctx context.Context, log zerolog.Logger) {
	log.Info().Ctx(context.Background()).Msg("Background") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badZerologCtxTODO(ctx context.Context) {
	zerolog.Ctx(context.TODO()).Info().Msg("TODO") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badLogCtxBackground(ctx context.Context) {
	log.Ctx(context.Background()).Info().Msg("Background") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badContextCtxBackground(ctx context.Context, base zerolog.Logger) {
	l := base.With().Ctx(context.Background()).Logger()
	l.Info().Msg("Background on the logger") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundVariable(ctx context.Context, log zerolog.Logger, debug bool) {
	bg := context.Background()
	if debug {
		bg = context.TODO()
	}
	log.Info().Ctx(bg).Msg("Background in a variable") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInMemory(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	_ = &bg
	log.Info().Ctx(bg).Msg("Background in memory") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlace(ctx context.Context, log zerolog.Logger) {
	e := log.Info()
	e.Ctx(context.Background())
	e.Msg("Background in place") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// A fresh context replaces the one the chain had.
func badEventCtxBackgroundOverCtxLogger(ctx context.Context, base zerolog.Logger) {
	l := base.With().Ctx(ctx).Logger()
	l.Info().Ctx(context.Background()).Msg("Background replaces ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundUpdatedInLoop(ctx context.Context, log zerolog.Logger, n int, debug bool) {
	bg := context.Background()
	for range n {
		if debug {
			bg = context.TODO()
		}
		log.Info().Ctx(bg).Msg("Background updated in a loop") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

type freshContextHolder struct{ ctx context.Context }

func badEventCtxBackgroundInField(ctx context.Context, log zerolog.Logger) {
	var h freshContextHolder
	h.ctx = context.Background()
	log.Info().Ctx(h.ctx).Msg("Background in a field") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundStoredThroughPointer(ctx context.Context, log zerolog.Logger, pc *context.Context) {
	*pc = context.Background()
	log.Info().Ctx(*pc).Msg("Background stored through a pointer") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodEventCtxThroughPointer(ctx context.Context, log zerolog.Logger, pc *context.Context) {
	log.Info().Ctx(*pc).Msg("through a pointer") // OK - the caller's value is not known
}

func goodEventCtxBackgroundUpdatedByClosure(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	func() {
		bg = ctx
		log.Info().Ctx(bg).Msg("updated by a closure") // OK - ctx is stored
	}()
	func() {
		log.Info().Ctx(bg).Msg("captured, updated elsewhere") // OK - not known to be fresh
	}()
}

func goodEventCtxFromChannel(ctx context.Context, log zerolog.Logger, ch chan context.Context) {
	log.Info().Ctx(<-ch).Msg("from a channel") // OK - not known to be fresh
}

var globalBackground = context.Background()

// A global can be changed anywhere, so it is not taken as fresh.
func goodEventCtxGlobalBackground(ctx context.Context, log zerolog.Logger) {
	log.Info().Ctx(globalBackground).Msg("global") // OK - not known to be fresh
}

func goodEventCtxFromFuncValue(ctx context.Context, log zerolog.Logger, mk func() context.Context) {
	log.Info().Ctx(mk()).Msg("func value") // OK - not known to be fresh
}

func freshContextHelper(ctx context.Context) context.Context { return ctx }

func goodEventCtxFromHelper(ctx context.Context, log zerolog.Logger) {
	log.Info().Ctx(freshContextHelper(ctx)).Msg("from a helper") // OK - not Background itself
}

func goodEventCtxDerivedFromBackground(ctx context.Context, log zerolog.Logger) {
	derived := context.WithoutCancel(context.Background())
	log.Info().Ctx(derived).Msg("derived context") // OK - not Background itself
}

func goodEventCtxBackgroundOrCtx(ctx context.Context, log zerolog.Logger, detached bool) {
	c := ctx
	if detached {
		c = context.Background()
	}
	log.Info().Ctx(c).Msg("ctx on one path") // OK - ctx on one path
}

func goodEventCtxBackgroundWithoutCtxInScope(log zerolog.Logger) {
	log.Info().Ctx(context.Background()).Msg("no ctx in scope") // OK - no ctx to pass
}

// ===== FRESH CONTEXTS AFTER Ctx(ctx) =====

// Event.Ctx replaces the context of the event, so the last Ctx call on a
// path decides. A fresh context given after Ctx(ctx) replaces ctx (#258).

func badEventCtxBackgroundAfterCtxChained(ctx context.Context, log zerolog.Logger) {
	log.Info().Ctx(ctx).Ctx(context.Background()).Msg("x") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxTODOAfterCtxInVariable(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.TODO()).Msg("x") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOverCtx(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	e.Msg("Background in place over ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceAfterCtxInPlace(ctx context.Context, log zerolog.Logger) {
	e := log.Info()
	e.Ctx(ctx)
	e.Ctx(context.Background())
	e.Msg("Background in place after ctx in place") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOverCtxLogger(ctx context.Context, base zerolog.Logger) {
	l := base.With().Ctx(ctx).Logger()
	e := l.Info()
	e.Ctx(context.Background())
	e.Msg("Background in place over the logger's ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnOnePath(ctx context.Context, log zerolog.Logger, detached bool) {
	e := log.Info().Ctx(ctx)
	if detached {
		e.Ctx(context.Background())
	}
	e.Msg("Background on one path") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxOrBackgroundOnBranches(ctx context.Context, log zerolog.Logger, detached bool) {
	e := log.Info()
	if detached {
		e.Ctx(context.Background())
	} else {
		e.Ctx(ctx)
	}
	e.Msg("ctx on one path, Background on the other") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundAfterDefer(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	defer e.Msg("deferred, Background before the return") // want `zerolog call chain missing .Ctx\(ctx\)`
	e.Ctx(context.Background())
}

func badEventCtxBackgroundAfterCtxAfterDefer(ctx context.Context, log zerolog.Logger) {
	e := log.Info()
	defer e.Msg("deferred, Background after ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
	e.Ctx(ctx)
	e.Ctx(context.TODO())
}

func badEventCtxBackgroundInLoopAfterDefer(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info()
	defer e.Msg("deferred, Background in a loop after ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
	e.Ctx(ctx)
	for range n {
		e.Ctx(context.Background())
	}
}

func goodEventCtxInLoopAfterDefer(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info()
	defer e.Msg("deferred, ctx in a loop after ctx") // OK - ctx is the last
	e.Ctx(ctx)
	for range n {
		e.Ctx(context.Background())
		e.Ctx(ctx)
	}
}

func badEventCtxBackgroundAfterCtxInLoop(ctx context.Context, log zerolog.Logger, n int) {
	for range n {
		e := log.Info().Ctx(ctx)
		e.Ctx(context.Background())
		e.Msg("Background after ctx in a loop") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

// The documented form on a Context: a fresh context replaces ctx there too.
func badContextCtxBackgroundAfterCtx(ctx context.Context, base zerolog.Logger) {
	l := base.With().Ctx(ctx).Ctx(context.Background()).Logger()
	l.Info().Msg("Background after ctx on the logger") // want `zerolog call chain missing .Ctx\(ctx\)`
}

type freshEventHolder struct{ e *zerolog.Event }

// A store of the event after a fresh Ctx call keeps the fresh context, though
// the value stored has ctx in its chain (#277).

func badEventCtxBackgroundInPlaceOverCtxStoredAfter(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	h := &freshEventHolder{e}
	h.e.Msg("Background in place over ctx, stored after") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnOnePathStoredAfter(ctx context.Context, log zerolog.Logger, detached bool) {
	e := log.Info().Ctx(ctx)
	if detached {
		e.Ctx(context.Background())
	}
	(&freshEventHolder{e}).e.Msg("Background on one path, stored after") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOverCtxPickedAfter(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	x := e
	if cond {
		x = e.Str("k", "v")
	}
	x.Msg("Background in place over ctx, picked on a branch after") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodEventCtxAfterBackgroundStoredWithCtx(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	h := &freshEventHolder{e.Ctx(ctx)}
	h.e.Msg("ctx after Background, stored") // OK - ctx is the last
}

func goodEventCtxBackgroundBeforeAnotherEventStored(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	h := &freshEventHolder{e}
	e.Ctx(context.Background())
	h.e = log.Warn().Ctx(ctx)
	h.e.Msg("Background on the event replaced after") // OK - another event
}

func goodEventCtxAfterBackgroundChained(ctx context.Context, log zerolog.Logger) {
	log.Info().Ctx(context.Background()).Ctx(ctx).Msg("x") // OK - ctx is the last
}

func goodEventCtxInPlaceAfterBackground(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(context.TODO())
	e.Ctx(ctx)
	e.Msg("ctx in place after TODO") // OK - ctx is the last
}

func goodEventCtxAfterBackgroundInPlace(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	e.Ctx(ctx).Msg("ctx after Background in place") // OK - ctx is the last
}

func goodEventCtxAfterBackgroundOnOnePath(ctx context.Context, log zerolog.Logger, detached bool) {
	e := log.Info().Ctx(ctx)
	if detached {
		e.Ctx(context.Background())
		e.Ctx(ctx)
	}
	e.Msg("ctx after Background on one path") // OK - ctx is the last on each path
}

func goodEventCtxAfterBackgroundAfterDefer(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	defer e.Msg("deferred, ctx before the return") // OK - ctx is the last
	e.Ctx(context.Background())
	e.Ctx(ctx)
}

func goodEventCtxBackgroundOnAnotherEvent(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	other := log.Warn().Ctx(ctx)
	other.Ctx(context.Background())
	e.Msg("Background on another event") // OK - e keeps ctx
}

// A fresh Ctx call on a value that can be the event replaces its context on
// the runs where it is that event (#416).
func badEventCtxBackgroundOnEitherEvent(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	other := log.Warn().Ctx(ctx)
	either := e
	if cond {
		either = other
	}
	either.Ctx(context.Background())
	e.Msg("Background on e or another event") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// A fresh context given to Ctx on a Phi of events replaces the context of
// whichever event the Phi is, so it counts for each (#315).

func badEventCtxBackgroundInPlaceOnPhi(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	e.Ctx(context.Background())
	e.Msg("Background in place on a Phi of events with ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodEventCtxAfterBackgroundInPlaceOnPhi(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	e.Ctx(context.Background())
	e.Ctx(ctx)
	e.Msg("ctx after Background in place on a Phi of events") // OK - ctx is the last
}

func badEventCtxBackgroundInPlaceOnPhiAfterCtx(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info()
	if cond {
		e = log.Warn()
	}
	e.Ctx(ctx)
	e.Ctx(context.Background())
	e.Msg("Background after ctx in place on a Phi of events") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOnPhiThroughStr(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	e.Str("k", "v").Ctx(context.Background())
	e.Msg("Background in place on a field of a Phi of events") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOnPhiInLoop(ctx context.Context, log zerolog.Logger, n int, cond bool) {
	e := log.Info().Ctx(ctx)
	for range n {
		if cond {
			e = log.Warn().Ctx(ctx)
		}
		e.Ctx(context.Background())
		e.Msg("Background in place on a Phi of events in a loop") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

func goodEventCtxBackgroundInPlaceOnPhiOfLastIteration(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info().Ctx(ctx)
	for range n {
		e.Msg("Background on the event of the last iteration") // OK - another event is stored after
		e.Ctx(context.Background())
		e = log.Warn().Ctx(ctx)
	}
}

// The same holds for a Phi of events read back from memory, on either side of
// the fresh Ctx call (#325).

func badEventCtxBackgroundInPlaceOnPhiReadBack(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	e.Ctx(context.Background())
	(&freshEventHolder{e}).e.Msg("Background in place on a Phi of events, read back") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOnPhiStoredAfter(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	e.Ctx(context.Background())
	h := &freshEventHolder{e}
	h.e.Msg("Background in place on a Phi of events, stored after") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundInPlaceOnPhiReadBackForCtx(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	(&freshEventHolder{e}).e.Ctx(context.Background())
	e.Msg("Background in place on a Phi of events read back") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodEventCtxAfterBackgroundInPlaceOnPhiReadBack(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	e.Ctx(context.Background())
	e.Ctx(ctx)
	(&freshEventHolder{e}).e.Msg("ctx after Background in place on a Phi of events, read back") // OK - ctx is the last
}

func goodEventCtxBackgroundInPlaceOnPhiReadBackCtxAfter(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	(&freshEventHolder{e}).e.Ctx(context.Background())
	(&freshEventHolder{e}).e.Ctx(ctx)
	e.Msg("ctx after Background in place on a Phi of events read back") // OK - ctx is the last
}

func goodEventCtxBackgroundOnOtherPhiReadBack(ctx context.Context, log zerolog.Logger, cond bool, other *zerolog.Event) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	f := other
	if cond {
		f = log.Error()
	}
	(&freshEventHolder{f}).e.Ctx(context.Background())
	(&freshEventHolder{e}).e.Msg("Background on another Phi of events") // OK
}

// A fresh Ctx call on another Phi that shares an event with the receiver
// replaces its context on the runs where the two are one event: a Phi that is
// an edge of the receiver (#431), or one that takes the receiver as an edge
// (#438).

func badEventCtxBackgroundOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	e.Msg("Background on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnPhiTakingReceiver(ctx context.Context, log zerolog.Logger, a, b bool) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	f := log.Error().Ctx(ctx)
	if b {
		f = e
	}
	f.Ctx(context.Background())
	e.Msg("Background on a Phi that takes the receiver") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxTODOOnChainOfEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Str("k", "v").Ctx(context.TODO())
	e.Msg("TODO on a chain of an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnEdgeOfEdgePhi(ctx context.Context, log zerolog.Logger, a, b, c bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	g := log.Debug().Ctx(ctx)
	if c {
		g = f
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = g
	}
	f.Ctx(context.Background())
	e.Msg("Background on an edge of an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnEdgePhiAfterCtx(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info()
	if a {
		f = log.Warn()
	}
	e := log.Error()
	if b {
		e = f
	}
	e.Ctx(ctx)
	f.Ctx(context.Background())
	e.Msg("Background on an edge of the Phi after ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnPhiTakingReceiverAfterCtx(ctx context.Context, log zerolog.Logger, a, b bool) {
	e := log.Info()
	if a {
		e = log.Warn()
	}
	f := log.Error()
	if b {
		f = e
	}
	e.Ctx(ctx)
	f.Ctx(context.Background())
	e.Msg("Background on a Phi that takes the receiver after ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// The same holds for a receiver read back from memory: past the store, the
// path carries the value stored, and a read of one Phi stored before it on
// every path is that Phi.

func badEventCtxBackgroundOnEdgePhiReadBack(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	(&freshEventHolder{e}).e.Msg("Background on an edge of the Phi, read back") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnPhiTakingReceiverReadBack(ctx context.Context, log zerolog.Logger, a, b bool) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	f := log.Error().Ctx(ctx)
	if b {
		f = e
	}
	f.Ctx(context.Background())
	(&freshEventHolder{e}).e.Msg("Background on a Phi that takes the receiver, read back") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBackgroundOnEdgePhiStoredBefore(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	h := &freshEventHolder{e}
	f.Ctx(context.Background())
	h.e.Msg("Background on an edge of the Phi, stored before") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodEventCtxBackgroundOnPhiOfOtherEvents(ctx context.Context, log zerolog.Logger, a bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	f.Ctx(context.Background())
	e.Msg("Background on a Phi of other events") // OK - f is never e
}

func goodEventCtxBackgroundOnEdgePhiAfterTerminator(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	e.Msg("Background on an edge of the Phi after") // OK - the fresh call runs after
	f.Ctx(context.Background())
}

func goodEventCtxBackgroundOnEdgePhiThatReturns(ctx context.Context, log zerolog.Logger, a, b, c bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	if c {
		f.Ctx(context.Background())
		return
	}
	e.Msg("Background on an edge of the Phi, then a return") // OK - no run gets here after the fresh call
}

func goodEventCtxBackgroundOnPhiTakingReceiverThatReturns(ctx context.Context, log zerolog.Logger, a, b, c bool) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	f := log.Error().Ctx(ctx)
	if b {
		f = e
	}
	if c {
		f.Ctx(context.Background())
		return
	}
	e.Msg("Background on a Phi that takes the receiver, then a return") // OK - no run gets here after the fresh call
}

func goodEventCtxBackgroundOnEdgePhiReadBackOther(ctx context.Context, log zerolog.Logger, a bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	f.Ctx(context.Background())
	(&freshEventHolder{e}).e.Msg("Background on a Phi of other events, read back") // OK - f is never e
}

// #467: a Ctx call given the context in scope on the same value as a fresh
// Ctx call before it runs on the same event, whichever event that is, so it
// undoes the fresh call.

func goodEventCtxAfterBackgroundOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	f.Ctx(ctx)
	e.Msg("ctx after Background on an edge of the Phi") // OK - f has ctx again, whichever event it is
}

func goodEventCtxAfterBackgroundOnPhiTakingReceiver(ctx context.Context, log zerolog.Logger, a, b bool) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	f := log.Error().Ctx(ctx)
	if b {
		f = e
	}
	f.Ctx(context.Background())
	f.Ctx(ctx)
	e.Msg("ctx after Background on a Phi that takes the receiver") // OK - f has ctx again, whichever event it is
}

func goodEventCtxAfterBackgroundOnEdgePhiWithCallBetween(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	f.Str("k", "v")
	f.Ctx(ctx)
	e.Msg("ctx after Background, a call between") // OK - f has ctx again, whichever event it is
}

func badEventCtxAfterBackgroundOnOtherValue(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	g := log.Debug().Ctx(ctx)
	if a {
		g = f
	}
	f.Ctx(context.Background())
	g.Ctx(ctx)
	e.Msg("ctx on another value after Background on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxBeforeBackgroundOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(ctx)
	f.Ctx(context.Background())
	e.Msg("ctx before Background on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxAfterBackgroundOnEdgePhiOnSomePaths(ctx context.Context, log zerolog.Logger, a, b, c bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	if c {
		f.Ctx(ctx)
	}
	e.Msg("ctx on some paths after Background on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func badEventCtxAfterTerminatorAfterBackgroundOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	e.Msg("ctx after the terminator, after Background on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(ctx)
}

// The fresh call runs on the event f holds on one iteration, and the Ctx call
// given ctx on the event f holds on the next, after the Phi of the loop takes
// another event.
func badEventCtxAfterBackgroundOnLoopPhiRunAgain(ctx context.Context, log zerolog.Logger, a bool, n int) {
	e := log.Info().Ctx(ctx)
	f := e
	for range n {
		f.Ctx(ctx)
		e.Msg("ctx after Background on the Phi of the iteration before") // want `zerolog call chain missing .Ctx\(ctx\)`
		f.Ctx(context.Background())
		f = log.Warn()
		if a {
			f = e
		}
	}
}

// LIMITATION(#430) (false positive): The walk back from the terminator does
// not know the branch conditions, so it takes the path through both branches,
// which no run takes.
func limitationEventCtxBackgroundOnExclusiveBranch(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if !cond {
		e.Ctx(context.Background())
	}
	if cond {
		e.Msg("Background on the other branch") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
}

// LIMITATION (false negative): A fresh context given to Ctx counts only for
// a receiver that holds the same run of an event made in a loop on every
// path. last holds the run before, whose Ctx call is not looked at.
func limitationEventCtxBackgroundOnRunBefore(ctx context.Context, log zerolog.Logger, n int) {
	var last *zerolog.Event
	for range n {
		e := log.Info().Ctx(ctx)
		e.Ctx(context.Background())
		if last != nil {
			last.Msg("the run before") // LIMITATION: should report but doesn't
		}
		last = e
	}
}

// LIMITATION (false negative): A fresh context given to Ctx in a func literal
// called in place is not seen, so it does not replace the context the event
// had.
func limitationEventCtxBackgroundInFuncLiteralOverCtx(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	func() { e.Ctx(context.Background()) }()
	e.Msg("Background in a func literal over ctx") // LIMITATION: should report but doesn't
}

// LIMITATION (false negative): A fresh in-place Ctx call is not seen by a
// terminator in a closure, or in a func literal the event is passed to. The
// mirror of #139: the event reaches it through another reference, so the
// context it had before is taken to stay.
func limitationEventCtxBackgroundInPlaceTerminatorInClosure(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	func() {
		e.Msg("Background in place, terminator in a closure") // LIMITATION: should report but doesn't
	}()
}

func limitationEventCtxBackgroundInPlacePassedToFuncLiteral(ctx context.Context, log zerolog.Logger) {
	e := log.Info().Ctx(ctx)
	e.Ctx(context.Background())
	func(ev *zerolog.Event) {
		ev.Msg("Background in place, passed to a func literal") // LIMITATION: should report but doesn't
	}(e)
}

// LIMITATION (false negative): A fresh context in a variable whose address is
// given to a func literal more than once, as on two branches, is not taken as
// fresh. Given once, it is.
func limitationEventCtxBackgroundAddressGivenOnEachBranch(ctx context.Context, log zerolog.Logger, cond bool) {
	bg := context.Background()
	f := func(p *context.Context) {
		log.Info().Ctx(*p).Msg("Background, address given on each branch") // LIMITATION: should report but doesn't
	}
	if cond {
		f(&bg)
	} else {
		f(&bg)
	}
}

// ===== FRESH CONTEXTS IN CLOSURES AND FUNC LITERALS =====

// A variable a closure captures holds what is stored to it before the
// closure runs, and a parameter of a func literal what its calls pass (#214).

func badEventCtxBackgroundCaptured(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	func() {
		log.Info().Ctx(bg).Msg("Background captured") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func badEventCtxBackgroundCapturedTwice(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	func() {
		func() {
			log.Info().Ctx(bg).Msg("Background captured twice") // want `zerolog call chain missing .Ctx\(ctx\)`
		}()
	}()
}

func badEventCtxBackgroundCapturedByEscapingClosure(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	freshContextRun(func() {
		log.Info().Ctx(bg).Msg("Background captured, run elsewhere") // want `zerolog call chain missing .Ctx\(ctx\)`
	})
}

func badEventCtxBackgroundThroughFuncLiteralParam(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	f := func(p *context.Context) {
		log.Info().Ctx(*p).Msg("Background through a parameter") // want `zerolog call chain missing .Ctx\(\*p\)`
	}
	f(&bg)
}

type freshContextCounted struct {
	ctx context.Context
	n   int
}

func badEventCtxBackgroundThroughRecursiveFuncLiteral(ctx context.Context, log zerolog.Logger) {
	var f func(c freshContextCounted)
	f = func(c freshContextCounted) {
		log.Info().Ctx(c.ctx).Msg("Background passed on by a recursive call") // want `zerolog call chain missing .Ctx\(ctx\)`
		if c.n > 0 {
			c.n--
			f(c)
		}
	}
	f(freshContextCounted{ctx: context.Background(), n: 2})
}

func goodEventCtxCapturedUpdatedLater(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	defer func() {
		log.Info().Ctx(bg).Msg("deferred, ctx stored before the return") // OK - ctx at the return
	}()
	go func() {
		log.Info().Ctx(bg).Msg("go, ctx stored after") // OK - may run after ctx is stored
	}()
	bg = ctx
}

func goodEventCtxThroughFuncLiteralParamUpdatedByClosure(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	f := func(p *context.Context) {
		log.Info().Ctx(*p).Msg("updated by another closure") // OK - not known to be fresh
	}
	func() { bg = ctx }()
	f(&bg)
}

func goodEventCtxCapturedPointerUpdatedByClosure(ctx context.Context, log zerolog.Logger, pc *context.Context) {
	*pc = context.Background()
	func() { *pc = ctx }()
	func() {
		log.Info().Ctx(*pc).Msg("updated by another closure") // OK - not known to be fresh
	}()
}

func goodEventCtxCapturedUpdatedByNestedClosure(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	func() {
		func() { bg = ctx }()
		log.Info().Ctx(bg).Msg("updated by a nested closure") // OK - not known to be fresh
	}()
}

// A store that a walk of the function does not see, by a closure or through
// a pointer passed on, may put another context in the variable.

func goodEventCtxBackgroundUpdatedByClosureBeforeRead(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	func() { bg = ctx }()
	log.Info().Ctx(bg).Msg("updated by a closure before") // OK - not known to be fresh
}

func goodEventCtxBackgroundPassedOn(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	freshContextSet(&bg, ctx)
	log.Info().Ctx(bg).Msg("passed on by pointer") // OK - not known to be fresh
	func() {
		log.Info().Ctx(bg).Msg("captured, passed on by pointer") // OK - not known to be fresh
	}()
}

// ===== FRESH CONTEXTS THROUGH A CAPTURED POINTER =====

// A pointer that a closure loads from a variable it captures is what the
// variable holds. What it points to is fresh when nothing the walk does not
// see can write there, through the pointer or the variable (#274).

func badEventCtxBackgroundThroughCapturedPointerParam(ctx context.Context, log zerolog.Logger, pc *context.Context) {
	*pc = context.Background()
	func() {
		log.Info().Ctx(*pc).Msg("captured pointer parameter") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func badEventCtxBackgroundThroughCapturedLocalPointer(ctx context.Context, log zerolog.Logger) {
	bg := ctx
	pc := &bg
	*pc = context.Background()
	func() {
		log.Info().Ctx(*pc).Msg("captured pointer to a variable") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func badEventCtxBackgroundThroughCapturedPointerOnBranches(ctx context.Context, log zerolog.Logger, cond bool) {
	a, b := context.Background(), context.TODO()
	pc := &a
	if cond {
		pc = &b
	}
	func() {
		log.Info().Ctx(*pc).Msg("captured pointer to either variable") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func badEventCtxBackgroundThroughFuncLiteralParamInClosure(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	f := func(p *context.Context) {
		func() {
			log.Info().Ctx(*p).Msg("parameter captured") // want `zerolog call chain missing .Ctx\(\*p\)`
		}()
	}
	f(&bg)
}

func badEventCtxBackgroundThroughCapturedFieldPointer(ctx context.Context, log zerolog.Logger) {
	h := freshContextHolder{ctx: context.Background()}
	pc := &h.ctx
	func() {
		log.Info().Ctx(*pc).Msg("captured pointer to a field") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func goodEventCtxCapturedPointerPassedOn(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	pc := &bg
	freshContextSet(pc, ctx)
	func() {
		log.Info().Ctx(*pc).Msg("pointer passed on") // OK - not known to be fresh
	}()
}

func goodEventCtxCapturedPointerStoredElsewhere(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	pc := &bg
	h := freshContextPointerHolder{pc}
	freshContextSetHeld(h, ctx)
	func() {
		log.Info().Ctx(*pc).Msg("pointer stored elsewhere") // OK - not known to be fresh
	}()
}

func goodEventCtxCapturedPointerReplacedByClosure(ctx context.Context, log zerolog.Logger) {
	bg, other := context.Background(), ctx
	pc := &bg
	func() { pc = &other }()
	func() {
		log.Info().Ctx(*pc).Msg("another pointer put there by a closure") // OK - not known to be fresh
	}()
}

func goodEventCtxCapturedFieldPointerStructPassedOn(ctx context.Context, log zerolog.Logger) {
	h := freshContextHolder{ctx: context.Background()}
	pc := &h.ctx
	freshContextSetInHolder(&h, ctx)
	func() {
		log.Info().Ctx(*pc).Msg("the struct passed on") // OK - not known to be fresh
	}()
}

func badEventCtxBackgroundThroughCapturedPointerCopiedBack(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	pa := &bg
	pb := pa
	pa = pb
	func() {
		log.Info().Ctx(*pa).Msg("pointer copied back and forth") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func goodEventCtxCapturedPointerReplacedInGoroutine(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	pc := &bg
	go func() { pc = freshContextPointer(ctx) }()
	func() {
		log.Info().Ctx(*pc).Msg("another pointer put there by a goroutine") // OK - not known to be fresh
	}()
}

var freshContextGlobal context.Context

func goodEventCtxBackgroundInGlobal(ctx context.Context, log zerolog.Logger) {
	freshContextGlobal = context.Background()
	log.Info().Ctx(freshContextGlobal).Msg("a global") // OK - another goroutine may change it
}

// LIMITATION (false negative): A pointer read from a field of a struct is
// not followed to what is fresh there, as one read from a variable is.
func limitationEventCtxBackgroundThroughPointerInField(ctx context.Context, log zerolog.Logger) {
	bg := context.Background()
	h := freshContextPointerHolder{&bg}
	log.Info().Ctx(*h.p).Msg("pointer in a field") // LIMITATION: should report but doesn't
}

type freshContextPointerHolder struct{ p *context.Context }

func freshContextPointer(c context.Context) *context.Context { return &c }

func freshContextSetHeld(h freshContextPointerHolder, c context.Context) { *h.p = c }

func freshContextSetInHolder(h *freshContextHolder, c context.Context) { h.ctx = c }

func freshContextRun(f func()) { f() }

func freshContextSet(p *context.Context, c context.Context) { *p = c }
