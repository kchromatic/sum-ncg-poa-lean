import Lake
open Lake DSL
package «SumNCG» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "905b95818eb32af7874a58b427f50c1711a5e96c"
lean_lib DegreeDiameter
@[default_target] lean_lib NCG
