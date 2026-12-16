module

public import ANNS.ChapterII.RingedRankBasis
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # II.3.103. A basis of the fiber over the residue field -/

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
namespace LocalCoordinates
variable {I : Type u} [Finite I]

variable {x : X} (e : Trivialization M U I) (hx : x ∈ U)

abbrev κ (x : X) [IsLocalRing (X.presheaf.stalk x)] :=
  IsLocalRing.ResidueField (X.presheaf.stalk x)

variable [IsLocalRing (X.presheaf.stalk x)]

/-- The right-hand scalar action, transported across the tensor symmetry. -/
abbrev fiberAction (M : Modules.Mod X) (x : X) [IsLocalRing (X.presheaf.stalk x)] :
    Module (κ x) (stalk M x ⊗[X.presheaf.stalk x] κ x) :=
  (TensorProduct.comm (X.presheaf.stalk x) (stalk M x) (κ x)).toAddEquiv.module (κ x)

attribute [local instance] fiberAction

def swap (M : Modules.Mod X) (x : X) [IsLocalRing (X.presheaf.stalk x)] :
    stalk M x ⊗[X.presheaf.stalk x] κ x ≃ₗ[κ x] κ x ⊗[X.presheaf.stalk x] stalk M x :=
  (TensorProduct.comm (X.presheaf.stalk x) (stalk M x) (κ x)).toAddEquiv.linearEquiv (κ x)

theorem smul_tmul (v : stalk M x) (a c : κ x) :
    c • (v ⊗ₜ[X.presheaf.stalk x] a) = v ⊗ₜ[X.presheaf.stalk x] (c * a) := by
  apply (swap M x).injective
  rw [map_smul]
  exact TensorProduct.smul_tmul' c a v |>.symm

def fiberBasis (hx : x ∈ U) :
    Module.Basis I (κ x) (stalk M x ⊗[X.presheaf.stalk x] κ x) :=
  ((basis e hx).baseChange (κ x)).map (swap M x).symm

theorem fiberBasis_apply (j : I) :
    fiberBasis e hx j = basis e hx j ⊗ₜ[X.presheaf.stalk x] (1 : κ x) := by
  rw [fiberBasis,Module.Basis.map_apply,Module.Basis.baseChange_apply]
  rfl

include e hx in
theorem fiberBasis_card :
    Module.finrank (κ x) (stalk M x ⊗[X.presheaf.stalk x] κ x) = Nat.card I :=
  Module.finrank_eq_nat_card_basis (fiberBasis e hx)

end LocalCoordinates


end Twist
end Descent
end ANNS.ChapterII.Ringed
