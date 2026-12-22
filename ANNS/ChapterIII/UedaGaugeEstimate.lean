module

public import ANNS.ChapterIII.UedaSuprema

/-! # ANNS III.2.204. A uniform phase estimate for every primitive, in arbitrary dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter
open scoped Topology
variable {X J I : Type} [TopologicalSpace X] {A : Atlas X} {U : J → Opens X}
variable {x y : X} {f : X → ℂ}

variable {t : J → J → X → ℂ} {a : J → X → ℂ} {B : ℝ}

theorem Hol.divide (h : Hol A U a) (M : ℝ) :
    Hol A U (fun j x => a j x / (M : ℂ)) := by
  intro j x hx
  have u : AnalyticAt ℂ (a j ∘ (A.chart x).e.symm) ((A.chart x).e x) := h j x hx
  simp only [div_eq_mul_inv]
  exact u.mul analyticAt_const

namespace Refinement

variable (Q : Refinement A U)
variable [CompactSpace X] [ConnectedSpace X]

/-- The constant is chosen before the transition functions or the primitive.
The nonnegative bound C also controls the transition after changing unitary frames. -/
theorem scaled_gauge :
    ∃ L : ℝ, 0 < L ∧ ∀ (t : J → J → X → ℂ) (a : J → X → ℂ) (B : ℝ),
    Unitary U t → Hol A U a → 0 ≤ B → Residual U t a B →
    BddAbove (sizes U a) ∧ ∃ C : ℝ, GaugeBound Q.patch (Q.pull t) C ∧
      C * supNorm U a ≤ L * B := by
  obtain ⟨K,hK,hT⟩ := Q.transfer
  have hk : 0 < K := zero_lt_one.trans_le hK
  let L := 1 + 20 * K
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  intro t a B ht ha hb e
  have hc (x : X) : ∃ j, x ∈ U j := by
    obtain ⟨i,hx⟩ := Q.covers x
    exact ⟨_,Q.inside i hx⟩
  obtain ⟨hfin,happrox⟩ := sup_finite hc ha ht hb e
  refine ⟨hfin,?_⟩
  let M := supNorm U a
  have hm : 0 ≤ M := norm_nonneg' hfin
  rcases hm.eq_or_lt with h|h
  · have tu : Unitary Q.patch (Q.pull t) :=
      fun i j x hi hj => ht _ _ x (Q.inside i hi) (Q.inside j hj)
    exact ⟨2,gauge_two tu,by change 2 * M ≤ _; rw [← h,mul_zero]; positivity⟩
  let f (j : J) (x : X) := a j x / (M : ℂ)
  have hn (j : J) (x : X) : ‖f j x‖ = ‖a j x‖ / M := by
    simp only [f,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  have hf : Normalized U f := by
    constructor
    · intro j x hx
      rw [hn,div_le_one h]
      exact norm_le_sup hfin hx
    intro ε hε
    obtain ⟨i,x,hx,hi⟩ := happrox (ε * M) (mul_pos hε h)
    refine ⟨i,x,hx,?_⟩
    rw [hn,lt_div_iff₀ h,sub_mul,one_mul]
    exact hi
  have he : Residual U t f (B / M) := by
    intro i j x hi hj
    have eq : t i j x * f j x - f i x = (t i j x * a j x - a i x) / (M : ℂ) := by
      dsimp [f]
      ring
    rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact div_le_div_of_nonneg_right (e i j x hi hj) hm
  refine ⟨L * (B / M),Q.normalized_gauge hK hT (ha.divide M) hf ht (div_nonneg hb hm) he,?_⟩
  change L * (B / M) * M ≤ _
  rw [mul_assoc,div_mul_cancel₀ _ h.ne']

theorem estimate :
    ∃ L : ℝ, 0 < L ∧ ∀ (t : J → J → X → ℂ) (a : J → X → ℂ),
      Unitary U t → Hol A U a → BddAbove (sizes (doubles U) (delta t a)) →
      BddAbove (sizes U a) ∧ distance Q.patch (Q.pull t) * supNorm U a ≤
        L * supNorm (doubles U) (delta t a) := by
  obtain ⟨L,hL,p⟩ := Q.scaled_gauge
  refine ⟨L,hL,?_⟩
  intro t a ht ha h
  obtain ⟨hb,C,hc,e⟩ := p t a _ ht ha (norm_nonneg' h) (residual_sup h)
  exact ⟨hb,(mul_le_mul_of_nonneg_right (distance_le hc) (norm_nonneg' hb)).trans e⟩

end Refinement

theorem uniform [CompactSpace X] [ConnectedSpace X] (A : Atlas X)
    (U : J → Opens X) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ (Q : Refinement A U) (L : ℝ), 0 < L ∧ ∀ (t : J → J → X → ℂ) (a : J → X → ℂ),
      Unitary U t → Hol A U a → BddAbove (sizes (doubles U) (delta t a)) →
      BddAbove (sizes U a) ∧ distance Q.patch (Q.pull t) * supNorm U a ≤
        L * supNorm (doubles U) (delta t a) := by
  obtain ⟨Q⟩ := refinement A U hc
  exact ⟨Q,Q.estimate⟩

end ANNS.ChapterIII.UedaEstimate
