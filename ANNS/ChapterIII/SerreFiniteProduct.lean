module

public import ANNS.ChapterIII.SerreGroupMaps

/-! # ANNS III.2.121. Cohomology of a finite product of module sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Serre

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000

namespace Group

variable {ι : Type} [Fintype ι] (F : ι → Coefficients A) (q : ℕ)

local instance (A : Atlas X) : HasFiniteBiproducts (Coefficients A) :=
  HasFiniteBiproducts.of_hasFiniteProducts

def biproductIso : Group A (⨁ F) q ≃ₗ[ℂ] (∀ i, Group A (F i) q) where
  toFun x i := act q (biproduct.π F i) x
  map_add' x y := funext fun i ↦ map_add (act q (biproduct.π F i)) x y
  map_smul' z x := funext fun i ↦ map_smul (act q (biproduct.π F i)) z x
  invFun t := ∑ i, act q (biproduct.ι F i) (t i)
  left_inv x := by
    simp only [act_comp]
    rw [← act_sum, biproduct.total, act_id]
  right_inv t := by
    funext i
    dsimp only
    rw [map_sum, Finset.sum_eq_single i]
    · rw [act_comp, biproduct.ι_π_self, act_id]
    · intro j _ ne
      rw [act_comp, biproduct.ι_π_ne _ ne, act_zero]
    · simp

def productIso : Group A (∏ᶜ F) q ≃ₗ[ℂ] (∀ i, Group A (F i) q) :=
  (change q (biproduct.isoProduct F).symm).trans (biproductIso F q)

end Group

end Serre

end ANNS.ChapterIII.ComplexGeometry
