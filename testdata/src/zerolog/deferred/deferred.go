// Package deferred covers deferred terminators and deferred closures, which run at
// the returns after the defer statement.
package deferred

import (
	"context"

	"github.com/rs/zerolog"
)

// ===== DEFERRED TERMINATORS AND Ctx AFTER THE DEFER =====

// A deferred terminator runs at each return, so a Ctx call after the defer
// statement counts when it runs before every return (#122).

func goodDeferredMsgCtxAfterDefer(ctx context.Context, log zerolog.Logger) {
	e := log.Info()
	defer e.Msg("deferred, ctx after defer") // OK - .Ctx() runs before the return
	e.Ctx(ctx)
}

func goodDeferredMsgAfterEarlyReturn(ctx context.Context, log zerolog.Logger, cond bool) {
	if cond {
		return
	}
	e := log.Info()
	defer e.Msg("deferred after an early return") // OK - .Ctx() runs before the only return after it (#134)
	e.Ctx(ctx)
}

func goodDeferredMsgInBranch(ctx context.Context, log zerolog.Logger, cond bool) {
	if cond {
		e := log.Info()
		defer e.Msg("deferred in a branch") // OK - .Ctx() runs before the return after it (#134)
		e.Ctx(ctx)
	}
}

// An event made in a loop is another one on each iteration, so a Ctx call on
// a later one does not count (#156).
func badDeferredMsgCtxOnLaterIteration(ctx context.Context, log zerolog.Logger) {
	for i := 0; ; i++ {
		e := log.Info()
		if i == 0 {
			defer e.Msg("deferred, ctx on a later iteration") // want `zerolog call chain missing .Ctx\(ctx\)`
			continue
		}
		e.Ctx(ctx)
		return
	}
}

func goodDeferredMsgInLoopCtxSameIteration(ctx context.Context, log zerolog.Logger, n int) {
	for range n {
		e := log.Info()
		defer e.Msg("deferred in a loop, ctx on the same iteration") // OK - .Ctx() runs before the event is made again
		e.Ctx(ctx)
	}
}

func badDeferredMsgCtxBeforeOneReturn(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info()
	defer e.Msg("deferred, ctx before one return") // want `zerolog call chain missing .Ctx\(ctx\)`
	if cond {
		return
	}
	e.Ctx(ctx)
}

func badDeferredMsgNeverReturns(ctx context.Context, log zerolog.Logger) {
	e := log.Info()
	defer e.Msg("deferred, never returns") // want `zerolog call chain missing .Ctx\(ctx\)`
	for {
	}
}

func badDeferredMsgCtxOnOneBranch(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info()
	defer e.Str("k", "v").Msg("deferred, ctx on one branch") // want `zerolog call chain missing .Ctx\(ctx\)`
	if cond {
		e.Ctx(ctx)
	}
}

// The receiver is a Phi of two events, and the fresh Ctx call after the defer
// runs on whichever it is, as a walk back from a terminator that is not
// deferred has it (#427).
func badDeferredMsgFreshCtxOnPhiAfterDefer(ctx context.Context, log zerolog.Logger, cond bool) {
	e := log.Info().Ctx(ctx)
	if cond {
		e = log.Warn().Ctx(ctx)
	}
	defer e.Msg("deferred, fresh ctx after defer") // want `zerolog call chain missing .Ctx\(ctx\)`
	e.Ctx(context.Background())
}

// The fresh Ctx call after the defer runs on another Phi that shares an event
// with the deferred one: an edge of it (#431), or one that takes it as an
// edge (#438).

func badDeferredMsgFreshCtxOnEdgePhiAfterDefer(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer e.Msg("deferred, fresh ctx on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(context.Background())
}

func badDeferredMsgFreshCtxOnPhiTakingDeferredAfterDefer(ctx context.Context, log zerolog.Logger, a, b bool) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	defer e.Msg("deferred, fresh ctx on a Phi that takes it") // want `zerolog call chain missing .Ctx\(ctx\)`
	f := log.Error().Ctx(ctx)
	if b {
		f = e
	}
	f.Ctx(context.Background())
}

func badDeferredMsgFreshCtxOnPhiTakingDeferredInLoop(ctx context.Context, log zerolog.Logger, a, b bool, n int) {
	e := log.Info().Ctx(ctx)
	if a {
		e = log.Warn().Ctx(ctx)
	}
	defer e.Msg("deferred, fresh ctx on a Phi that takes it, in a loop") // want `zerolog call chain missing .Ctx\(ctx\)`
	for range n {
		f := log.Error().Ctx(ctx)
		if b {
			f = e
		}
		f.Ctx(context.Background())
	}
}

type deferredEventHolder struct{ e *zerolog.Event }

func badDeferredMsgReadBackFreshCtxOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer (&deferredEventHolder{e}).e.Msg("deferred, read back, fresh ctx on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(context.Background())
}

func goodDeferredMsgFreshCtxOnPhiTakenAfterDefer(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	defer e.Msg("deferred, the Phi taken after the defer") // OK - the deferred event is Error
	if b {
		e = f
	}
	f.Ctx(context.Background())
	_ = e
}

// #467: a Ctx call given the context in scope on the same value as a fresh
// Ctx call before it runs on the same event, whichever event that is, so it
// undoes the fresh call.
func goodDeferredMsgCtxAfterFreshCtxOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer e.Msg("deferred, ctx after a fresh ctx on an edge of the Phi") // OK - f has ctx again, whichever event it is
	f.Ctx(context.Background())
	f.Ctx(ctx)
}

func goodDeferredMsgCtxAfterTwoFreshCtxOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer e.Msg("deferred, ctx after two fresh ctx on an edge of the Phi") // OK - f has ctx again, whichever event it is
	f.Ctx(context.Background())
	f.Ctx(context.TODO())
	f.Ctx(ctx)
}

func goodDeferredMsgCtxAfterDeferUndoesFreshBefore(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	f.Ctx(context.Background())
	defer e.Msg("deferred, ctx after the defer undoes a fresh ctx before it") // OK - f has ctx again at the return
	f.Ctx(ctx)
}

// The defer statement runs on the first iteration, after the fresh call on the
// event f holds. The Ctx call given ctx on the next iteration is on the event
// f holds then, after the Phi of the loop takes another one.
func badDeferredInLoopCtxOnPhiMadeAgainAfterDefer(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info().Ctx(ctx)
	f := e
	for i := 0; ; i++ {
		f.Ctx(ctx)
		if i == n {
			return
		}
		f.Ctx(context.Background())
		if i == 0 {
			defer e.Msg("deferred in a loop, ctx on the Phi made again after the defer") // want `zerolog call chain missing .Ctx\(ctx\)`
		}
		f = log.Warn()
	}
}

func badDeferredMsgCtxOnOtherValueAfterFreshCtxOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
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
	defer e.Msg("deferred, ctx on another value after a fresh ctx on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(context.Background())
	g.Ctx(ctx)
}

func badDeferredMsgCtxOnOtherValueBetween(ctx context.Context, log zerolog.Logger, a, b bool) {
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
	defer e.Msg("deferred, ctx on another value between") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(context.Background())
	g.Ctx(ctx)
	f.Ctx(ctx)
}

func badDeferredMsgCtxBeforeFreshCtxOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer e.Msg("deferred, ctx before a fresh ctx on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(ctx)
	f.Ctx(context.Background())
}

func badDeferredMsgCtxOnSomePathsAfterFreshCtxOnEdgePhi(ctx context.Context, log zerolog.Logger, a, b, c bool) {
	f := log.Info().Ctx(ctx)
	if a {
		f = log.Warn().Ctx(ctx)
	}
	e := log.Error().Ctx(ctx)
	if b {
		e = f
	}
	defer e.Msg("deferred, ctx on some paths after a fresh ctx on an edge of the Phi") // want `zerolog call chain missing .Ctx\(ctx\)`
	f.Ctx(context.Background())
	if c {
		f.Ctx(ctx)
	}
}

// The fresh call runs on the event f holds on one iteration, and the Ctx call
// given ctx, right before the return, on the event f holds on the next, after
// the Phi of the loop takes another event.
func badDeferredMsgCtxAfterFreshCtxOnLoopPhiRunAgain(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info().Ctx(ctx)
	defer e.Msg("deferred, ctx after a fresh ctx on the Phi of the iteration before") // want `zerolog call chain missing .Ctx\(ctx\)`
	f := e
	for i := 0; ; i++ {
		f.Ctx(ctx)
		if i == n {
			return
		}
		f.Ctx(context.Background())
		f = log.Warn()
	}
}

// The deferred receiver is the Phi of a loop, and the fresh Ctx call runs on
// it on a later iteration, when it holds the Warn event of the iteration
// before, not the deferred Info event.
func goodDeferredMsgFreshCtxOnLoopPhiLaterIteration(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		if attempt == 0 {
			defer e.Msg("deferred, fresh ctx on the next event") // OK - Info has ctx at the return
		} else {
			e.Ctx(context.Background())
		}
		e = log.Warn().Ctx(ctx)
	}
}

// The fresh Ctx call runs on the loop Phi on the iteration that defers, when
// it holds the deferred event.
func badDeferredMsgFreshCtxOnLoopPhiSameIteration(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		if attempt == 0 {
			defer e.Msg("deferred, fresh ctx on the same iteration") // want `zerolog call chain missing .Ctx\(ctx\)`
			e.Ctx(context.Background())
		}
		e = log.Warn().Ctx(ctx)
	}
}

// The loop Phi runs again with the deferred event when the branch that makes
// a new event is not taken, so the fresh Ctx call after the loop can run on it
// (#432).
func badDeferredMsgFreshCtxAfterLoopPhiFedBack(ctx context.Context, log zerolog.Logger, n int, cond bool) {
	e := log.Info().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		if attempt == 0 {
			defer e.Msg("deferred, loop Phi fed back") // want `zerolog call chain missing .Ctx\(ctx\)`
		}
		if cond {
			e = log.Warn().Ctx(ctx)
		}
	}
	e.Ctx(context.Background())
}

// The Phi runs again on a later iteration, but picks one of two events made
// once, before the loop, so it can hold the deferred event again (#432).
func badDeferredMsgFreshCtxOnPhiOfEventsMadeOnce(ctx context.Context, log zerolog.Logger, n int, cond bool) {
	a := log.Info().Ctx(ctx)
	b := log.Warn().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		e := a
		if cond {
			e = b
		}
		if attempt == 0 {
			defer e.Msg("deferred, Phi of events made once") // want `zerolog call chain missing .Ctx\(ctx\)`
		} else {
			e.Ctx(context.Background())
		}
	}
}

// The same, with the fresh Ctx call on a path that leaves the loop, so the
// walk back from the defer does not pass it: only the walk forward, which
// keeps the Phi of events made once, finds it.
func badDeferredMsgFreshCtxOnPhiOfEventsMadeOnceThenBreak(ctx context.Context, log zerolog.Logger, n int, cond bool) {
	a := log.Info().Ctx(ctx)
	b := log.Warn().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		e := a
		if cond {
			e = b
		}
		if attempt == 0 {
			defer e.Msg("deferred, Phi of events made once, then break") // want `zerolog call chain missing .Ctx\(ctx\)`
			continue
		}
		e.Ctx(context.Background())
		break
	}
}

// The loop Phi runs again with the Info event of the next iteration, which is
// made in the loop, so it is not the deferred one.
func goodDeferredMsgFreshCtxAfterLoopOnNextRun(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Warn().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		a := log.Info().Ctx(ctx)
		if attempt == 1 {
			defer e.Msg("deferred, the Info event of the iteration before") // OK - the Ctx call after the loop is on a later Info event
		}
		e = a
	}
	e.Ctx(context.Background())
}

func goodDeferredChainCtxOnEachBranch(ctx context.Context, other context.Context, log zerolog.Logger, cond bool) {
	e := log.Info()
	defer e.Str("k", "v").Msg("deferred chain, ctx on each branch") // OK - .Ctx() runs on every path to the return
	if cond {
		e.Ctx(ctx)
	} else {
		e.Ctx(other)
	}
}

// A fresh Ctx call counts at an edge with context of its own only for a return
// it can run before (#446). On the path to the first return, the last Ctx
// call sets the context. The second return has no fresh call before it.
func goodDeferredMsgFreshCtxBeforeOtherReturn(ctx context.Context, log zerolog.Logger, c, d bool) {
	lc := log.With().Ctx(ctx).Logger()
	e := lc.Info()
	r := e
	if c {
		w := log.Warn()
		w.Ctx(ctx)
		r = w
	}
	defer r.Msg("deferred, fresh ctx before another return") // OK
	if d {
		e.Ctx(context.Background())
		e.Ctx(ctx)
		return
	}
}

func badDeferredMsgFreshCtxBeforeReturn(ctx context.Context, log zerolog.Logger, c, d bool) {
	lc := log.With().Ctx(ctx).Logger()
	e := lc.Info()
	r := e
	if c {
		w := log.Warn()
		w.Ctx(ctx)
		r = w
	}
	defer r.Msg("deferred, fresh ctx before the return") // want `zerolog call chain missing .Ctx\(ctx\)`
	if d {
		e.Ctx(context.Background())
	}
}

// A Ctx call after the defer, on a Phi with an edge that Event.Discard
// returns, may run on nil, as for the nil constant (#442). Discard on the
// deferred event disables it, but its hooks still run with no context.

func badDeferredMsgCtxOnPhiWithOwnDiscard(ctx context.Context, log zerolog.Logger, c bool) {
	e := log.Info()
	defer e.Msg("deferred, ctx on a Phi of the event and its Discard") // want `zerolog call chain missing .Ctx\(ctx\)`
	d := e
	if c {
		d = e.Discard()
	}
	d.Ctx(ctx)
}

func badDeferredMsgFreshCtxOnPhiWithOtherDiscard(ctx context.Context, log zerolog.Logger, c bool) {
	e := log.Info().Ctx(ctx)
	defer e.Msg("deferred, fresh ctx on a Phi of the event and another's Discard") // want `zerolog call chain missing .Ctx\(ctx\)`
	d := e
	if c {
		d = log.Warn().Discard()
	}
	d.Ctx(context.Background())
}

// LIMITATION(#430) (false positive): The walk from the defer does not know the
// branch conditions, so it takes a path that no run takes: attempt == 0 and
// attempt == 1 on the same iteration.
func limitationDeferredMsgFreshCtxOnExclusiveBranch(ctx context.Context, log zerolog.Logger, n int) {
	e := log.Info().Ctx(ctx)
	for attempt := 0; attempt < n; attempt++ {
		if attempt == 0 {
			defer e.Msg("deferred, fresh ctx on another iteration") // want `zerolog call chain missing .Ctx\(ctx\)`
		}
		if attempt == 1 {
			e.Ctx(context.Background())
		}
		e = log.Warn().Ctx(ctx)
	}
}

// ===== DEFERRED CLOSURES =====

func evilDeferredClosure(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		logger.Info().Msg("deferred") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

func evilDeferredClosureWithCtx(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		logger.Info().Ctx(ctx).Msg("deferred with ctx") // OK
	}()
}

func evilDeferredNested(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		defer func() {
			logger.Info().Msg("nested defer") // want `zerolog call chain missing .Ctx\(ctx\)`
		}()
	}()
}

func evilDeferredNestedWithCtx(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		defer func() {
			logger.Info().Ctx(ctx).Msg("nested defer with ctx") // OK
		}()
	}()
}

// ===== DEFERRED LOGGING =====

func badDeferredLog(ctx context.Context, logger zerolog.Logger) {
	e := logger.Info()
	defer e.Msg("deferred") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodDeferredLogWithCtx(ctx context.Context, logger zerolog.Logger) {
	e := logger.Info().Ctx(ctx)
	defer e.Msg("deferred with ctx") // OK
}

// Test case: Deferred bound method call
// The bound method (method value) should also be checked for deferred calls
func badDeferredBoundMethod(ctx context.Context, logger zerolog.Logger) {
	e := logger.Info()
	msg := e.Msg
	defer msg("deferred bound method") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodDeferredBoundMethodWithCtx(ctx context.Context, logger zerolog.Logger) {
	e := logger.Info().Ctx(ctx)
	msg := e.Msg
	defer msg("deferred bound method with ctx") // OK
}

// A chain run by a go statement is checked as a deferred one is (#78).
func badGoStatementLog(ctx context.Context, logger zerolog.Logger) {
	go logger.Info().Msg("go") // want `zerolog call chain missing .Ctx\(ctx\)`
}

func goodGoStatementLogWithCtx(ctx context.Context, logger zerolog.Logger) {
	go logger.Info().Ctx(ctx).Msg("go with ctx") // OK
}

func badGoStatementBoundMethod(ctx context.Context, logger zerolog.Logger) {
	msg := logger.Info().Msg
	go msg("go bound method") // want `zerolog call chain missing .Ctx\(ctx\)`
}

// ===== PANIC RECOVERY =====

func badPanicRecoveryEvent(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		if r := recover(); r != nil {
			logger.Error().Interface("panic", r).Msg("recovered") // want `zerolog call chain missing .Ctx\(ctx\)`
		}
	}()
	panic("test")
}

func goodPanicRecoveryWithCtx(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		if r := recover(); r != nil {
			logger.Error().Ctx(ctx).Interface("panic", r).Msg("recovered with ctx") // OK
		}
	}()
	panic("test")
}

func goodPanicRecoveryEvent(ctx context.Context, logger zerolog.Logger) {
	defer func() {
		if r := recover(); r != nil {
			logger.Error().Ctx(ctx).Interface("panic", r).Msg("recovered with ctx") // OK
		}
	}()
	panic("test")
}

// ===== DEFER WITH CLOSURE =====

func badDeferWithClosure(ctx context.Context, logger zerolog.Logger) {
	e := logger.Info()
	defer func() {
		e.Msg("defer closure") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
}

// ===== DEFER WITH NAMED RETURN =====

func badDeferNamedReturn(ctx context.Context, logger zerolog.Logger) (err error) {
	defer func() {
		if err != nil {
			logger.Error().Err(err).Msg("failed") // want `zerolog call chain missing .Ctx\(ctx\)`
		}
	}()
	return nil
}

func goodDeferNamedReturnWithCtx(ctx context.Context, logger zerolog.Logger) (err error) {
	defer func() {
		if err != nil {
			logger.Error().Ctx(ctx).Err(err).Msg("failed with ctx") // OK
		}
	}()
	return nil
}

// ===== DEFERRED CLOSURES AND THE STORES THAT REACH THEM =====

// A closure that is only deferred runs at the returns after the defer
// statement, so only the stores that reach them can be what it reads (#123).

func goodDeferredClosureCtxAfterDefer(ctx context.Context, logger zerolog.Logger) {
	l := logger
	defer func() {
		l.Info().Msg("deferred closure, ctx after defer") // OK - l has ctx at the return
	}()
	l = l.With().Ctx(ctx).Logger()
}

func goodDeferredClosureInBranch(ctx context.Context, logger zerolog.Logger, cond bool) {
	if cond {
		l := logger.With().Ctx(ctx).Logger()
		defer func() {
			l.Info().Msg("deferred closure in a branch") // OK - l has ctx wherever the closure runs (#135)
		}()
	}
}

func goodDeferredClosureInLoop(ctx context.Context, logger zerolog.Logger, n int) {
	for range n {
		l := logger.With().Ctx(ctx).Logger()
		defer func() {
			l.Info().Msg("deferred closure in a loop") // OK - each l has ctx (#135)
		}()
	}
}

// A variable declared in a loop is another one on each iteration, so a store
// on a later one is not to the variable a closure deferred earlier captures
// (#156).
func badDeferredClosureCtxOnLaterIteration(ctx context.Context, logger zerolog.Logger) {
	for i := 0; ; i++ {
		l := logger
		if i == 0 {
			defer func() {
				l.Info().Msg("deferred closure, ctx on a later iteration") // want `zerolog call chain missing .Ctx\(ctx\)`
			}()
			continue
		}
		l = logger.With().Ctx(ctx).Logger()
		return
	}
}

// A store after the defer statement counts only up to the declaration on the
// next iteration: the stores after it are to another variable (#233).

func goodDeferredClosureInLoopAssignedTwice(ctx context.Context, logger zerolog.Logger, items []int) {
	for _, it := range items {
		l := logger
		l = logger.With().Ctx(ctx).Int("it", it).Logger()
		defer func() {
			l.Info().Msg("deferred closure in a loop, assigned twice") // OK - each l has ctx when the closure runs
		}()
	}
}

func goodDeferredClosureInLoopStructField(ctx context.Context, logger zerolog.Logger, items []int) {
	type holder struct{ l zerolog.Logger }
	for range items {
		h := holder{l: logger}
		h.l = logger.With().Ctx(ctx).Logger()
		defer func() {
			h.l.Info().Msg("deferred closure in a loop, field assigned twice") // OK - each h.l has ctx when the closure runs
		}()
	}
}

func badDeferredClosureInLoopChangedAfter(ctx context.Context, logger zerolog.Logger, items []int) {
	for range items {
		l := logger.With().Ctx(ctx).Logger()
		defer func() {
			l.Info().Msg("deferred closure in a loop, changed after the defer") // want `zerolog call chain missing .Ctx\(ctx\)`
		}()
		l = logger
	}
}

// On a path that skips a defer statement, nothing is deferred, and what is
// stored there does not count.

func goodDeferredClosureInBranchUpdatedAfter(ctx context.Context, logger zerolog.Logger, cond bool) {
	l := logger
	if cond {
		defer func() {
			l.Info().Msg("deferred in a branch, updated after") // OK - l has ctx at every return the defer reaches
		}()
		l = l.With().Ctx(ctx).Logger()
	}
}

func badDeferredClosureInBranchUpdatedOnOnePath(ctx context.Context, logger zerolog.Logger, a, b bool) {
	l := logger
	if a {
		defer func() {
			l.Info().Msg("deferred in a branch, updated on one path") // want `zerolog call chain missing .Ctx\(ctx\)`
		}()
		if b {
			l = l.With().Ctx(ctx).Logger()
		}
	}
}

func goodDeferredPointerArgInBranchUpdatedAfter(ctx context.Context, logger zerolog.Logger, cond bool) {
	l := logger
	if cond {
		defer func(p *zerolog.Logger) {
			p.Info().Msg("deferred pointer in a branch, updated after") // OK - l has ctx at every return the defer reaches
		}(&l)
		l = l.With().Ctx(ctx).Logger()
	}
}

func badDeferredClosureInBranch(ctx context.Context, logger zerolog.Logger, cond bool) {
	if cond {
		l := logger
		defer func() {
			l.Info().Msg("deferred closure in a branch, no ctx") // want `zerolog call chain missing .Ctx\(ctx\)`
		}()
	}
}

func badDeferredClosureCtxBeforeOneReturn(ctx context.Context, logger zerolog.Logger, cond bool) {
	l := logger
	defer func() {
		l.Info().Msg("deferred closure, ctx before one return") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
	if cond {
		return
	}
	l = l.With().Ctx(ctx).Logger()
}

func badDeferredClosureCtxLost(ctx context.Context, logger zerolog.Logger) {
	l := logger.With().Ctx(ctx).Logger()
	defer func() {
		l.Info().Msg("deferred closure, ctx lost") // want `zerolog call chain missing .Ctx\(ctx\)`
	}()
	l = logger
}

func badClosureDeferredAndCalled(ctx context.Context, logger zerolog.Logger) {
	l := logger
	f := func() {
		l.Info().Msg("closure deferred and called") // want `zerolog call chain missing .Ctx\(ctx\)`
	}
	defer f()
	f()
	l = l.With().Ctx(ctx).Logger()
}

// ===== PANICS =====

// LIMITATION (false negative): A deferred terminator is checked at the
// returns after the defer statement. A panic before the Ctx call also runs
// it, without the context.
func limitationDeferredTerminatorPanicBeforeCtx(ctx context.Context, logger zerolog.Logger, cond bool) {
	e := logger.Info()
	defer e.Msg("deferred, a panic before ctx") // LIMITATION: should report but doesn't
	if cond {
		panic("before ctx")
	}
	e.Ctx(ctx)
}

// LIMITATION (false negative): The same, with the panic in a call on the
// event: Object runs the marshaler it is given, which may panic. This is
// deferPanicProg in proof/ZerologLintCtx/Chain.lean.
func limitationDeferredTerminatorPanicInCall(ctx context.Context, logger zerolog.Logger, obj zerolog.LogObjectMarshaler) {
	e := logger.Info()
	defer e.Msg("deferred, a call that may panic before ctx") // LIMITATION: should report but doesn't
	e.Object("k", obj)
	e.Ctx(ctx)
}

// LIMITATION (false negative): A deferred closure reads what it captures at
// the returns after the defer statement. A panic in Object runs it with the
// event that e holds then, which has no context. This is deferWorld in
// proof/ZerologLintCtx/Guards.lean.
func limitationDeferredClosurePanicInCall(ctx context.Context, logger zerolog.Logger, obj zerolog.LogObjectMarshaler) {
	e := logger.Info()
	defer func() {
		e.Msg("deferred closure, a call that may panic before ctx") // LIMITATION: should report but doesn't
	}()
	e.Object("k", obj)
	e = logger.Info().Ctx(ctx)
}
