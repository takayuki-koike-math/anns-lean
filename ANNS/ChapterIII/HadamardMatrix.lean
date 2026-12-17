module

public import ANNS.ChapterIII.OperatorCoefficients
public import Oka.Hadamard

/-! # ANNS III.2.15. Oka's Hadamard lemma in vector form and its value at zero. -/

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

open Atlas

namespace PointBlowup

variable {A : Atlas X} {p : X}

/-- Oka supplies the scalar identity, including the choice of representatives
away from the center. Only their germs need to be analytic. -/
theorem matrix_factor {g : H n → H m} (ha : AnalyticAt ℂ g 0) (h : g 0 = 0) :
    ∃ L : H n → H n →L[ℂ] H m, AnalyticAt ℂ L 0 ∧
      L 0 = fderiv ℂ g 0 ∧ ∀ v, L v v = g v := by
  have hg (j : Fin m) : AnalyticAt ℂ (fun v ↦ g v j) 0 :=
    good_pi.mp (plain_iff.mpr ha) j
  choose c hc he using fun j ↦ Oka.Cartan.hadamard (ContinuousLinearEquiv.refl ℂ (H n)) (hg j)
  let C (v : H n) (i : Fin n) (j : Fin m) := c j i v
  let d : (H n →L[ℂ] H m) ≃L[ℂ] Fin n → H m := ContinuousLinearEquiv.piRing (Fin n)
  let L := d.symm ∘ C
  have hC : AnalyticAt ℂ C 0 := plain_iff.mp
    (good_components.mpr fun i ↦ good_pi.mpr fun j ↦ hc j i)
  have hL : AnalyticAt ℂ L 0 := (d.symm.analyticAt _).comp hC
  have hE (v : H n) : L v v = g v := by
    change (LinearEquiv.piRing ℂ (H m) (Fin n) ℂ).symm (C v) v = _
    rw [LinearEquiv.piRing_symm_apply]
    funext j
    rw [Finset.sum_apply]
    have hs := he j v
    simp only [h,Pi.zero_apply,sub_zero,Oka.Cartan.coord,ContinuousLinearEquiv.refl_apply] at hs
    exact (Finset.sum_congr rfl (fun i _ ↦ mul_comm (v i) (c j i v))).trans hs.symm
  refine ⟨L,hL,?_,hE⟩
  have hd := hL.differentiableAt.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℂ) (0 : H n))
  have hd' := (hd.congr_of_eventuallyEq (f₁ := g)
    (Eventually.of_forall fun v ↦ (hE v).symm)).fderiv
  simpa using hd'.symm

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
