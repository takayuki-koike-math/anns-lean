module

public import ANNS.ChapterIII.SiuWeightTest

/-! # ANNS III.2.103. A Siu level as the simultaneous failure of countably many multiplier tests. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}
open WeightedIntegral ComplexGeometry.Multiplier
variable {a B : ℝ}

def factor (n k : ℕ) (c : ℝ) : ℝ := ((n:ℝ) + k) / c

theorem factor_pos [NeZero k] (n : ℕ) (hp : 0 < c) : 0 < factor n k c := by
  unfold factor
  have := NeZero.pos k
  positivity

theorem choose_dimension (n : ℕ) (hc : 0 < c) (hd : d < c) :
    ∃ j : ℕ, factor n (j+1) c * d < ((j+1:ℕ):ℝ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((n:ℝ)*d/(c-d))
  have hs := (div_lt_iff₀ (sub_pos.mpr hd)).mp hj
  refine ⟨j,?_⟩
  unfold factor
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc]
  push_cast
  nlinarith

/-- The weight is psh on the tube, before restriction to the zero slice. -/
def testWeight (u : H n → WithBot ℝ) (c : ℝ) (k : ℕ) : H (n+k) → WithBot ℝ :=
  scale (factor n k c) ∘ peak u k

theorem test_psh [NeZero k] (ho : IsOpen U) (hu : Psh U u) (hc : 0 < c) :
    Psh (domain k U) (testWeight u c k) :=
  (peak_psh ho hu).scale_pos (factor_pos n hc) (domain_open ho)

/-- The zero-slice test concerns the multiplier ideal *upstairs*.
It does not use the multiplier ideal of the restricted psh function. -/
def obstructed (u : H n → WithBot ℝ) (c : ℝ) (k : ℕ) : Set (H n) :=
  {x | ¬ Near volume (extended ∘ testWeight u c k) (fun _ => 1) (incl n k x)}

theorem rate_iff [NeZero n] (ho : IsOpen U) (hu : Psh U u) (hx : x ∈ U)
    (h : Valid u x) (hc : 0 < c) :
    c ≤ number u x ↔ ∀ j : ℕ, x ∈ obstructed u c (j+1) := by
  constructor
  · intro hle j
    have ht : ((n+(j+1) : ℕ):ℝ) ≤ factor n (j+1) c * c := by
      rw [factor,div_mul_cancel₀ _ hc.ne',Nat.cast_add]
    exact test_diverges (factor_pos n hc) ht (peak_upper_barrier ho hu hx h hc hle)
  intro hh
  by_contra! hlt
  obtain ⟨d,hd,hd'⟩ := exists_between hlt
  obtain ⟨j,hj⟩ := choose_dimension n hc hd'
  exact hh j (test_converges (factor_pos n hc) hj (peak_lower_barrier ho hu hx h hd))

theorem level_eq [NeZero n] (ho : IsOpen U) (hu : Psh U u)
    (hf : U ⊆ closure {z | u z ≠ ⊥}) (hc : 0 < c) :
    {x ∈ U | c ≤ number u x} = U ∩ ⋂ j : ℕ, obstructed u c (j+1) := by
  ext x
  simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
  exact and_congr_right fun hx => rate_iff ho hu hx ⟨U,ho,hx,hu,hf⟩ hc

end ANNS.ChapterIII.SiuLevels

