// Package zerologsrc pins the zerolog that ../../lean_test.go loads from the
// module cache, to compare the library model of internal/zerologapi with what
// zerolog does. It is a module of its own, so that the analyzer does not
// require zerolog.
package zerologsrc

import (
	_ "github.com/rs/zerolog"
	_ "github.com/rs/zerolog/log"
)
