module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Tactic

/-! # Smooth inverse coordinates on open neighborhoods, for ANNS I.8.1

Smoothness is asserted on the entire source and target of the restricted
partial homeomorphism, not just at the distinguished point.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology ContDiff

namespace ANNS.SmoothLocalInverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_coordinates {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {a : E} (ha : a ∈ U)
    (hinv : (fderiv ℝ f a).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F,a ∈ e.source ∧ e.source ⊆ U ∧
      (∀ x,e x = f x) ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hf.contDiffAt (hU.mem_nhds ha)
  obtain ⟨T,hT⟩ := hinv
  have hderiv : HasFDerivAt f (T : E →L[ℝ] F) a := by
    rw [hT]
    exact (hfa.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hfa.toOpenPartialHomeomorph f hderiv (by simp)
  have hreg : ∀ᶠ x in 𝓝 a,(fderiv ℝ f x).IsInvertible :=
    (hfa.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨T,hT⟩)
  obtain ⟨V,hVsub,hVopen,haV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds ha) hreg)
  let e := e₀.restrOpen V hVopen
  have hesub : e.source ⊆ U := fun x hx ↦ (hVsub hx.2).1
  have hefun : ∀ x,e x = f x := fun _ ↦ rfl
  have hforward : ContDiffOn ℝ ∞ e e.source := hf.mono hesub
  refine ⟨e,⟨hfa.mem_toOpenPartialHomeomorph_source hderiv (by simp),haV⟩,
    hesub,hefun,hforward,?_⟩
  intro y hy
  have hx := e.map_target hy
  have hfx := hf.contDiffAt (hU.mem_nhds (hesub hx))
  obtain ⟨S,hS⟩ := (hVsub hx.2).2
  have hd : HasFDerivAt e (S : E →L[ℝ] F) (e.symm y) := by
    change HasFDerivAt f (S : E →L[ℝ] F) (e.symm y)
    rw [hS]
    exact (hfx.differentiableAt (by simp)).hasFDerivAt
  exact (e.contDiffAt_symm hy hd hfx).contDiffWithinAt

end ANNS.SmoothLocalInverse
