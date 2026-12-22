module

public import ANNS.ChapterIII.GraphLocalization

/-! # ANNS III.2.135. Testing maximal derivatives with localized continuous linear functionals -/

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

variable {P : Pair V W H F} {M : F →L[ℂ] F} {N : H →L[ℂ] H}


variable [CompleteSpace H] [CompleteSpace F]

/-- A bounded functional on the target with a bounded transpose on the test
    core can be used against the weak graph if it is fixed by a localizer.
    In particular no completeness of the underlying Riemannian metric is needed. -/
theorem Local.test_functional (hl : Local P M) (hd : DenseRange P.j)
    (A : F →L[ℂ] ℂ) (B : H →L[ℂ] ℂ)
    (hloc : ∀ z, A (M z) = A z) (hcore : ∀ t, B (P.j t) = A (P.k (P.a t)))
    {u : H} {v : F} (h : P.Weak u v) : B u = A v := by
  let w := (InnerProductSpace.toDual ℂ F).symm A
  let y := (InnerProductSpace.toDual ℂ H).symm B
  have hA (z : F) : ⟪z,w⟫_ℂ = conj (A z) := by
    rw [← inner_conj_symm,show ⟪w,z⟫_ℂ = A z from InnerProductSpace.toDual_symm_apply ..]
  have hB (z : H) : ⟪z,y⟫_ℂ = conj (B z) := by
    rw [← inner_conj_symm,show ⟪y,z⟫_ℂ = B z from InnerProductSpace.toDual_symm_apply ..]
  have hy : P.dual.Weak w y := by
    intro t
    change ⟪P.j t,y⟫_ℂ = ⟪P.k (P.a t),w⟫_ℂ
    rw [hB,hA,hcore]
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose f hf using hs
  rw [show s = P.j ∘ f from funext fun i ↦ (hf i).symm] at ht
  have hL := hl.smooth_limit h hy ht
  simp only [hA,hloc,← hcore] at hL
  have hR := (B.continuous.tendsto u).comp ht
  exact (starRingEnd ℂ).injective (tendsto_nhds_unique (hR.star) hL)

end ANNS.ChapterIII.Friedrichs
