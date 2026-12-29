import Felsen.Prelude
import FloatLib.Floats.Formats.BinaryInterchange.Configured
import FloatLib.Tactic.FloatDecide
import FloatLib.Tactic.Roundoff

namespace FelsenFloat

open FloatLib.Floats

abbrev JsNumber := Binary64

@[inline] def abs (x : Binary64) : Binary64 :=
  ExecFloat.Binary.abs x

@[inline] def sqrt (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt x

@[inline] def min (a b : Binary64) : Binary64 :=
  ExecFloat.Binary.minimum a b

@[inline] def max (a b : Binary64) : Binary64 :=
  ExecFloat.Binary.maximum a b

@[inline] def isNaN (x : Binary64) : Bool :=
  ExecFloat.Binary.isNaN x

@[inline] def isFinite (x : Binary64) : Bool :=
  ExecFloat.Binary.isFinite x

end FelsenFloat
