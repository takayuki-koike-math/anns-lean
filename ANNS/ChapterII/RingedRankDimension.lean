module

public import ANNS.ChapterII.RingedRankResidue

/-! # II.3.103. The formula for locally ringed spaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

open SheafOfModules

open LocalCoordinates

namespace Fiber
variable {Y : LocallyRingedSpace.{u}} (F : Modules.Mod Y.toRingedSpace)
variable (y : Y)

abbrev residueAlgebra : Algebra (Y.presheaf.stalk y) (Y.residueField y) :=
  inferInstanceAs (Algebra (Y.presheaf.stalk y) (IsLocalRing.ResidueField (Y.presheaf.stalk y)))

attribute [local instance] residueAlgebra

theorem algebraMap_apply (r : Y.presheaf.stalk y) :
    algebraMap (Y.presheaf.stalk y) (Y.residueField y) r = Y.residue y r := rfl

abbrev action : Module (Y.residueField y)
    (stalk F y ⊗[Y.presheaf.stalk y] Y.residueField y) := fiberAction F y

attribute [local instance] action

def dimension : ℕ :=
  Module.finrank (Y.residueField y) (stalk F y ⊗[Y.presheaf.stalk y] Y.residueField y)

variable {F}

theorem definition_3_103_dimension (h : FiniteLocallyFree F) :
    rank h y = Module.finrank (Y.residueField y)
      (stalk F y ⊗[Y.presheaf.stalk y] Y.residueField y) :=
  rank_eq_finrank_fiber h y

theorem locally_constant (h : FiniteLocallyFree F) : IsLocallyConstant (dimension F) :=
  residueRank_locally_constant h

theorem fixed {r : ℕ} (h : Rank F r) : dimension F y = r :=
  residueRank_fixed h y

theorem finite (h : FiniteLocallyFree F) : FiniteDimensional (Y.residueField y)
    (stalk F y ⊗[Y.presheaf.stalk y] Y.residueField y) :=
  fiber_finite h y

end Fiber


end Twist
end Descent
end ANNS.ChapterII.Ringed
