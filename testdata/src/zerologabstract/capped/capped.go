// Package capped holds a shape that is silent at the fixpoint:
// with the round cap lowered to one (TestAbstractCappedFallback)
// the fixpoint cannot converge, and the fallback reports the
// terminator rather than judging it silent on a state below the
// fixpoint.
package capped

import (
	"context"

	"github.com/rs/zerolog"
)

func cappedGood(ctx context.Context, log zerolog.Logger) {
	log.Info().Ctx(ctx).Msg("capped") // want `zerolog call chain missing .Ctx\(ctx\)`
}
