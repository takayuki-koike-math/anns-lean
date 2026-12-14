module

public import ANNS.ChapterI.LiouvilleNumbers
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Baire.Lemmas

/-! # ANNS chapter-end Exercise I.4

`Dio τ` uses the distance to the actual closed subset Z of R, as in ANNS.
We relate it to the integer-numerator formulation of Definition I.1.6.
For measure, mathlib supplies the summable-covering/Borel–Cantelli part;
the finite-denominator correction from Appendix pp. 866–868 is proved here.
For category, the residual set of Liouville numbers already used in I.1.7
gives the meagreness of the whole union directly.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace ANNS.DiophantineMeasure

/-- Euclidean distance to the integer subset of R. -/
noncomputable def integerDistance (x : ℝ) : ℝ := Metric.infDist x (range ((↑) : ℤ → ℝ))

theorem integerDistance_lower_iff (x r : ℝ) :
    r ≤ integerDistance x ↔ ∀ m : ℤ, r ≤ |x - m| := by
  rw [integerDistance, Metric.le_infDist (range_nonempty ((↑) : ℤ → ℝ))]
  constructor
  · intro h m
    simpa [Real.dist_eq] using h (mem_range_self m)
  · rintro h _ ⟨m, rfl⟩
    simpa [Real.dist_eq] using h m

/-- The fixed-exponent set defined in Exercise I.4. -/
def Dio (τ : ℝ) : Set ℝ := {α | Irrational α ∧
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → C * (q : ℝ) ^ (-τ) ≤ integerDistance (q * α)}

theorem mem_Dio_iff (τ α : ℝ) : α ∈ Dio τ ↔ Irrational α ∧
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ m : ℤ, C / (q : ℝ) ^ τ ≤ |(q : ℝ) * α - m| := by
  simp only [Dio, mem_ofPred_eq, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv,
    integerDistance_lower_iff]

theorem diophantine_iff_exists_Dio (α : ℝ) :
    ChapterI.Diophantine α ↔ ∃ τ : ℝ, 1 < τ ∧ α ∈ Dio τ := by
  constructor
  · intro h
    have hi := h.irrational
    obtain ⟨C, hC, τ, hτ, hb⟩ := h
    exact ⟨τ, hτ, (mem_Dio_iff τ α).mpr ⟨hi, C, hC, hb⟩⟩
  · rintro ⟨τ, hτ, hα⟩
    obtain ⟨_, C, hC, hb⟩ := (mem_Dio_iff τ α).mp hα
    exact ⟨C, hC, τ, hτ, hb⟩

theorem diophantine_eq_iUnion :
    {α : ℝ | ChapterI.Diophantine α} = ⋃ (τ : ℝ) (_ : 1 < τ), Dio τ := by
  ext α
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  exact diophantine_iff_exists_Dio α

theorem isMeagre_diophantine : IsMeagre {α : ℝ | ChapterI.Diophantine α} :=
  eventually_residual_liouville.mono (fun _ h => ChapterI.not_diophantine_of_liouville h)

theorem isMeagre_Dio {τ : ℝ} (hτ : 1 < τ) : IsMeagre (Dio τ) :=
  isMeagre_diophantine.mono (fun α hα => (diophantine_iff_exists_Dio α).mpr ⟨τ, hτ, hα⟩)

theorem integerDistance_nat_mul_pos {α : ℝ} (hα : Irrational α) {q : ℕ} (hq : 0 < q) :
    0 < integerDistance ((q : ℝ) * α) := by
  apply (Real.isClosed_range_intCast.notMem_iff_infDist_pos (range_nonempty ((↑) : ℤ → ℝ))).mp
  rintro ⟨m, hm⟩
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hne : α ≠ (m : ℝ) / q := by
    simpa only [Int.cast_natCast] using hα.ne_rational m (q : ℤ)
  apply hne
  apply (eq_div_iff hqne).mpr
  nlinarith

/-- A positive common lower bound for finitely many positive denominators, capped by one. -/
theorem finite_positive_lower_bound (w : ℕ → ℝ) (hw : ∀ q : ℕ, 0 < q → 0 < w q) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ q : ℕ, 0 < q → q < N → C ≤ w q := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, le_rfl, fun q _ hq => by omega⟩
  | succ N ih =>
    by_cases hN : N = 0
    · subst N
      exact ⟨1, zero_lt_one, le_rfl, fun q hq hlt => by omega⟩
    obtain ⟨C, hC, hC1, hCb⟩ := ih
    refine ⟨min C (w N), lt_min hC (hw N (Nat.pos_of_ne_zero hN)),
      (min_le_left _ _).trans hC1, ?_⟩
    intro q hq hlt
    by_cases hqN : q < N
    · exact (min_le_left _ _).trans (hCb q hq hqN)
    · have he : q = N := by omega
      subst q
      exact min_le_right _ _

theorem abs_mul_sub (α : ℝ) (q : ℕ) (m : ℤ) (hq : 0 < q) :
    |(q : ℝ) * α - m| = (q : ℝ) * |α - (m : ℝ) / q| := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← abs_of_pos hqpos, ← abs_mul]
  congr 1
  rw [abs_of_pos hqpos]
  field_simp

theorem mem_Dio_of_not_liouvilleWith {τ α : ℝ} (hα : Irrational α)
    (hn : ¬ LiouvilleWith (τ + 1) α) : α ∈ Dio τ := by
  have he : ∀ᶠ q : ℕ in atTop, ∀ m : ℤ,
      1 / (q : ℝ) ^ (τ + 1) ≤ |α - (m : ℝ) / q| := by
    have hh : ¬ ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
        α ≠ (m : ℝ) / q ∧ |α - (m : ℝ) / q| < 1 / (q : ℝ) ^ (τ + 1) :=
      fun h => hn ⟨1, h⟩
    filter_upwards [not_frequently.mp hh] with q hq m
    apply le_of_not_gt
    intro hm
    exact hq ⟨m, by simpa only [Int.cast_natCast] using hα.ne_rational m (q : ℤ), hm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have htail (q : ℕ) (hq : 0 < q) (hqN : N ≤ q) :
      1 / (q : ℝ) ^ τ ≤ integerDistance ((q : ℝ) * α) := by
    apply (integerDistance_lower_iff _ _).mpr
    intro m
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hp : (q : ℝ) ^ (τ + 1) = (q : ℝ) ^ τ * q := by
      rw [Real.rpow_add hqpos, Real.rpow_one]
    rw [abs_mul_sub α q m hq]
    have hh := mul_le_mul_of_nonneg_left (hN q hqN m) hqpos.le
    rw [hp] at hh
    have hcancel : (q : ℝ) * (1 / ((q : ℝ) ^ τ * q)) = 1 / (q : ℝ) ^ τ := by
      field_simp
    rwa [hcancel] at hh
  obtain ⟨C, hC, hC1, hCb⟩ := finite_positive_lower_bound
    (fun q => integerDistance ((q : ℝ) * α) * (q : ℝ) ^ τ)
    (fun q hq => mul_pos (integerDistance_nat_mul_pos hα hq)
      (Real.rpow_pos_of_pos (by exact_mod_cast hq) τ)) N
  refine ⟨hα, C, hC, ?_⟩
  intro q hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hb : C / (q : ℝ) ^ τ ≤ integerDistance ((q : ℝ) * α) := by
    by_cases hqN : q < N
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hqpos τ)).mpr (hCb q hq hqN)
    · exact (div_le_div_of_nonneg_right hC1 (Real.rpow_pos_of_pos hqpos τ).le).trans
        (htail q hq (by omega))
  simpa only [Real.rpow_neg (Nat.cast_nonneg q), div_eq_mul_inv] using hb

theorem ae_irrational : ∀ᵐ α : ℝ, Irrational α := by
  apply ae_iff.mpr
  have he : {α : ℝ | ¬ Irrational α} = range ((↑) : ℚ → ℝ) := by
    ext α
    simp [Irrational, mem_range]
  rw [he]
  exact (countable_range ((↑) : ℚ → ℝ)).measure_zero volume

theorem ae_mem_Dio {τ : ℝ} (hτ : 1 < τ) : ∀ᵐ α : ℝ, α ∈ Dio τ := by
  filter_upwards [ae_irrational, ae_not_liouvilleWith] with α hα hL
  exact mem_Dio_of_not_liouvilleWith hα (hL (τ + 1) (by linarith))

theorem volume_compl_Dio {τ : ℝ} (hτ : 1 < τ) : volume (Dio τ)ᶜ = 0 :=
  ae_iff.mp (ae_mem_Dio hτ)

theorem ae_diophantine : ∀ᵐ α : ℝ, ChapterI.Diophantine α :=
  (ae_mem_Dio (τ := 2) (by norm_num)).mono (fun α hα =>
    (diophantine_iff_exists_Dio α).mpr ⟨2, by norm_num, hα⟩)

theorem not_comeagre_diophantine : {α : ℝ | ChapterI.Diophantine α} ∉ residual ℝ :=
  fun h => not_isMeagre_of_mem_residual h isMeagre_diophantine

end ANNS.DiophantineMeasure

namespace ANNS.ChapterI

/-- ANNS Exercise I.4(i): every fixed-exponent set is meagre. -/
theorem exercise_4_i {τ : ℝ} (hτ : 1 < τ) : IsMeagre (DiophantineMeasure.Dio τ) :=
  DiophantineMeasure.isMeagre_Dio hτ

/-- ANNS Exercise I.4(ii): every fixed-exponent set has full Lebesgue measure. -/
theorem exercise_4_ii {τ : ℝ} (hτ : 1 < τ) : volume (DiophantineMeasure.Dio τ)ᶜ = 0 :=
  DiophantineMeasure.volume_compl_Dio hτ

/-- ANNS Exercise I.4(iii): the union is meagre, is not comeagre, and has full measure. -/
theorem exercise_4_iii :
    IsMeagre (⋃ (τ : ℝ) (_ : 1 < τ), DiophantineMeasure.Dio τ) ∧
      (⋃ (τ : ℝ) (_ : 1 < τ), DiophantineMeasure.Dio τ) ∉ residual ℝ ∧
      volume (⋃ (τ : ℝ) (_ : 1 < τ), DiophantineMeasure.Dio τ)ᶜ = 0 := by
  rw [← DiophantineMeasure.diophantine_eq_iUnion]
  exact ⟨DiophantineMeasure.isMeagre_diophantine, DiophantineMeasure.not_comeagre_diophantine,
    ae_iff.mp DiophantineMeasure.ae_diophantine⟩

end ANNS.ChapterI
