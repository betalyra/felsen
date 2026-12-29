import Std.Data.ExtHashMap
import Std.Data.ExtHashSet
import Felsen.BigInt
import Felsen.Array
import Felsen.Record

namespace Felsen

/-- Identity combinator for wrapper constructors in pure functional TypeScript. -/
def make {A : Type} (x : A) : A := x

end Felsen
