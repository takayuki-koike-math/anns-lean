module

public import ANNS.ChapterIII.UedaGaugeEstimate

/-! # ANNS III.2.209. An estimate uniform in the phases when a value of the primitive is fixed to zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open Set Function ComplexGeometry
variable {X I : Type} [TopologicalSpace X] {B : Atlas X} {U : I → Opens X}
variable {t : I → I → X → ℂ} {a : I → X → ℂ} {D : ℝ}

variable [CompactSpace X] [ConnectedSpace X]

theorem anchored (B : Atlas X) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : I → I → X → ℂ) (a : I → X → ℂ) (D : ℝ),
    Unitary U t → Hol B U a → 0 ≤ D → Residual U t a D →
    (∃ i x, x ∈ U i ∧ a i x = 0) → ∀ i x, x ∈ U i → ‖a i x‖ ≤ C * D := by
  obtain ⟨Q⟩ := refinement B U hc
  obtain ⟨K,hK,hT⟩ := Q.transfer
  have hk : 0 < K := zero_lt_one.trans_le hK
  refine ⟨2*K+1,by positivity,?_⟩
  rintro t a D ht ha hd e ⟨i,x,hx,hz⟩ j y hy
  obtain ⟨hf,hv⟩ := sup_finite hc ha ht hd e
  let M := supNorm U a
  have hM : 0 ≤ M := norm_nonneg' hf
  refine (norm_le_sup hf hy).trans ?_
  change M ≤ _
  rcases hM.eq_or_lt with h|h
  · rw [← h];positivity
  let f := fun i x => a i x / (M : ℂ)
  have hn (i : I) (x : X) : ‖f i x‖ = ‖a i x‖ / M := by
    simp only [f,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  have n : Normalized U f := by
    constructor
    · intro j x k
      rw [hn,div_le_one h]
      exact norm_le_sup hf k
    intro ε hε
    obtain ⟨l,z,hz,b⟩ := hv (ε*M) (mul_pos hε h)
    refine ⟨l,z,hz,?_⟩
    rw [hn,lt_div_iff₀ h,sub_mul,one_mul]
    exact b
  have r : Residual U t f (D/M) := by
    intro i j x hi hj
    have eq : t i j x * f j x - f i x = (t i j x * a j x - a i x) / (M : ℂ) := by
      dsimp [f]
      ring
    rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
    exact div_le_div_of_nonneg_right (e i j x hi hj) hM
  obtain ⟨l,hl⟩ := Q.covers x
  have k := Q.normalized_deficit hK hT (ha.divide M) n ht (div_nonneg hd hM) r l x hl
  change 1 - ‖f (Q.tag l) x‖ ≤ 2 * K * (D / M) at k
  have d := norm_compare ht r (Q.inside l hl) hx
  have z : f i x = 0 := by simp [f,hz]
  rw [z,norm_zero] at d
  have b : 1 ≤ (2*K+1) * (D/M) := by linarith only [k,d]
  rw [← mul_div_assoc,le_div_iff₀ h,one_mul] at b
  exact b

end ANNS.ChapterIII.UedaEstimate

