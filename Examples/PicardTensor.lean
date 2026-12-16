import ANNS.ChapterII.RingedDual
import ANNS.ChapterII.RingedComparison
import ANNS.ChapterII.RingedFreeKernel

open CategoryTheory AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent
noncomputable section
universe u

variable {X Y : RingedSpace.{u}} {M N : Modules.Mod X}

-- The addition of classes is the actual sheaf tensor product.
example (h : Modules.Invertible M) (k : Modules.Invertible N) :
    remark_3_104 X (lineClass ((Modules.tensor N).obj M) (Framing.invertible_tensor h k)) =
      remark_3_104 X (lineClass M h) + remark_3_104 X (lineClass N k) := by
  rw [Framing.remark_3_104_tensor h k,map_add]

-- A locally free inverse-image algebra gives an exact pullback.
example (f : X ⟶ Y) (h : Modules.LocallyFree (Modules.asModule f)) :
    ExactFunctor (Modules.inverse f) :=
  Modules.proposition_3_107_flat f (Twist.locally_free_flat h)
