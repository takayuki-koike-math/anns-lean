module

public import ANNS.ChapterIII.MaximalGraphFacts
public import ANNS.ChapterIII.FriedrichsLemma

/-! # ANNS III.2.107. Localized Green functionals and graph convergence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory LineDeriv
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
namespace ANNS.ChapterIII.Friedrichs
open L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K : E → ℝ} {ε : ℝ}


open GraphCore WithLp

variable {V W Z H F G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- For a multiplier supported in one coordinate chart, the localized
pairing is continuous in the L² norm of the primitive alone. -/
def Local (P : Pair V W H F) (M : F →L[ℂ] F) : Prop :=
  ∀ ⦃w y⦄, P.dual.Weak w y → ∀ {u : ℕ → H} {v : ℕ → F},
    (∀ i, P.Weak (u i) (v i)) → Tendsto u atTop (𝓝 0) →
    Tendsto (fun i ↦ ⟪M (v i),w⟫_ℂ) atTop (𝓝 0)

variable {P : Pair V W H F} {M : F →L[ℂ] F}

theorem local_sum {ι : Type*} (s : Finset ι) (m : ι → F →L[ℂ] F)
    (hm : ∀ i ∈ s, Local P (m i)) : Local P (∑ i ∈ s, m i) := by
  intro w y hw u v hv ht
  simpa only [sum_apply,sum_inner,Finset.sum_const_zero] using
    tendsto_finsetSum s fun i hi ↦ hm i hi hw hv ht

theorem Local.smooth_limit (hl : Local P M) {u v w y} (hv : P.Weak u v)
    (hw : P.dual.Weak w y) {a : ℕ → V} (ha : Tendsto (fun i ↦ P.j (a i)) atTop (𝓝 u)) :
    Tendsto (fun i ↦ ⟪M (P.k (P.a (a i))),w⟫_ℂ) atTop (𝓝 ⟪M v,w⟫_ℂ) := by
  have hs (i) : P.Weak (P.j (a i) - u) (P.k (P.a (a i)) - v) := by
    intro t
    have he : P.Weak (P.j (a i)) (P.k (P.a (a i))) := P.minimal_weak (P.test_mem (a i))
    rw [inner_sub_right,inner_sub_right,he t,hv t]
  have ht := hl hw hs (tendsto_sub_nhds_zero_iff.mpr ha)
  simp only [map_sub,inner_sub_left] at ht
  exact tendsto_sub_nhds_zero_iff.mp ht

end ANNS.ChapterIII.Friedrichs
