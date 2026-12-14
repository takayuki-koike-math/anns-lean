module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Tactic

/-! # Smooth local splittings of surjective families, for ANNS I.8.5

In local bundle coordinates, a smooth family of surjections admits a smooth
family of right inverses. The right inverse at the distinguished point is
constructed from surjectivity. The formula nearby is S₀ (B(x) S₀)⁻¹.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function
open scoped Topology ContDiff

namespace ANNS.SmoothRightInverse

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_rightInverse (B : E →L[ℝ] F) (hB : Surjective B) :
    ∃ S : F →L[ℝ] E,B.comp S=ContinuousLinearMap.id ℝ F := by
  obtain ⟨S,hS⟩ := B.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hB)
  refine ⟨S.toContinuousLinearMap,?_⟩
  ext y
  exact congrArg (fun T : F →ₗ[ℝ] F ↦ T y) hS

theorem exists_smooth_rightInverse {B : X → E →L[ℝ] F} {U : Set X} (hU : IsOpen U)
    (hB : ContDiffOn ℝ ∞ B U) {a : X} (ha : a ∈ U) (hsurj : Surjective (B a)) :
    ∃ W : Set X,IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
      ∃ S : X → F →L[ℝ] E,ContDiffOn ℝ ∞ S W ∧
        ∀ x ∈ W,(B x).comp (S x)=ContinuousLinearMap.id ℝ F := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨S₀,hS₀⟩ := exists_rightInverse (B a) hsurj
  let A : X → F →L[ℝ] F := fun x ↦ (B x).comp S₀
  have hA : ContDiffOn ℝ ∞ A U := hB.clm_comp contDiffOn_const
  have hinv : (A a).IsInvertible := by
    rw [show A a=ContinuousLinearMap.id ℝ F from hS₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ F,rfl⟩
  have hreg := (hA.continuousOn.continuousAt (hU.mem_nhds ha)).eventually hinv.eventually_nhds
  obtain ⟨W,hWsub,hW,haW⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds ha) hreg)
  let S := fun x ↦ S₀.comp (A x).inverse
  have hSi : ContDiffOn ℝ ∞ (fun x ↦ (A x).inverse) W := by
    intro x hx
    exact (hWsub hx).2.contDiffAt_map_inverse.comp_contDiffWithinAt x
      ((hA.mono (fun y hy ↦ (hWsub hy).1)) x hx)
  refine ⟨W,hW,haW,fun x hx ↦ (hWsub hx).1,S,contDiffOn_const.clm_comp hSi,?_⟩
  intro x hx
  change (B x).comp (S₀.comp (A x).inverse)=_
  rw [← ContinuousLinearMap.comp_assoc]
  exact (hWsub hx).2.self_comp_inverse

end ANNS.SmoothRightInverse
