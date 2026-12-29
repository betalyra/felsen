import Std.Data.ExtHashMap
import Std.Data.ExtHashSet
import TsLean.BigInt
import TsLean.Array
import TsLean.Record

namespace TsLean

/-- Identity combinator for wrapper constructors in pure functional TypeScript. -/
def make {A : Type} (x : A) : A := x

end TsLean
