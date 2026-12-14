module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Maps.Proper.Basic

/-! # ANNS Mini-Exercise I.3.11

Maxima and minima over a nonempty compact factor exist. Their appropriate
semicontinuity follows by projecting closed level sets, using I.3.2's compact
projection theorem. This is the Appendix's argument (pp. 799–800).
The distance-to-a-set results reuse mathlib, with positivity of the separating
function's denominator proved explicitly.
-/

@[expose] public section

open Set Metric

namespace ANNS.Semicontinuity

variable {Y Z R : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] [ConditionallyCompleteLinearOrder R]

/-- The supremum over the compact factor is attained by an upper semicontinuous function. -/
theorem exists_fiber_max {f : Y × Z → R} (hf : UpperSemicontinuous f) (y : Y) :
    ∃ z : Z, (⨆ w : Z, f (y, w)) = f (y, z) ∧ ∀ w, f (y, w) ≤ f (y, z) := by
  have hs : UpperSemicontinuous (fun z : Z => f (y, z)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z, _, hz⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set Z).Nonempty) isCompact_univ (hs.upperSemicontinuousOn univ)
  have hgreatest : IsGreatest (range fun w : Z => f (y, w)) (f (y, z)) := by
    refine ⟨mem_range_self z, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hz (mem_univ w)
  exact ⟨z, hgreatest.csSup_eq, fun w => hz (mem_univ w)⟩

/-- Projection of closed upper level sets proves upper semicontinuity of the maximum. -/
theorem upperSemicontinuous_fiber_max {f : Y × Z → R} (hf : UpperSemicontinuous f) :
    UpperSemicontinuous (fun y => ⨆ z : Z, f (y, z)) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  have hlevel : (fun y => ⨆ z : Z, f (y, z)) ⁻¹' Ici a = Prod.fst '' (f ⁻¹' Ici a) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, _⟩ := exists_fiber_max hf y
      refine ⟨(y, z), ?_, rfl⟩
      change a ≤ f (y, z)
      rw [← hz]
      exact hy
    · rintro ⟨⟨y, z⟩, hy, rfl⟩
      obtain ⟨w, hw, hmax⟩ := exists_fiber_max hf y
      change a ≤ ⨆ z : Z, f (y, z)
      rw [hw]
      exact le_trans hy (hmax z)
  rw [hlevel]
  exact isClosedMap_fst_of_compactSpace _ (hf.isClosed_preimage a)

/-- The dual statement gives an attained minimum without a separate proof. -/
theorem exists_fiber_min {f : Y × Z → R} (hf : LowerSemicontinuous f) (y : Y) :
    ∃ z : Z, (⨅ w : Z, f (y, w)) = f (y, z) ∧ ∀ w, f (y, z) ≤ f (y, w) :=
  exists_fiber_max (R := Rᵒᵈ) hf y

theorem lowerSemicontinuous_fiber_min {f : Y × Z → R} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun y => ⨅ z : Z, f (y, z)) :=
  upperSemicontinuous_fiber_max (R := Rᵒᵈ) hf

end ANNS.Semicontinuity

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.3.11(i), upper semicontinuity and existence of actual maxima. -/
theorem mini_exercise_3_11_i_upper {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] {f : Y × Z → ℝ} (hf : UpperSemicontinuous f) :
    UpperSemicontinuous (fun y => ⨆ z : Z, f (y, z)) ∧
      ∀ y, ∃ z, (⨆ w : Z, f (y, w)) = f (y, z) ∧ ∀ w, f (y, w) ≤ f (y, z) :=
  ⟨Semicontinuity.upperSemicontinuous_fiber_max hf, Semicontinuity.exists_fiber_max hf⟩

/-- ANNS Mini-Exercise I.3.11(i), lower semicontinuity and existence of actual minima. -/
theorem mini_exercise_3_11_i_lower {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Z] [Nonempty Z] {f : Y × Z → ℝ} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun y => ⨅ z : Z, f (y, z)) ∧
      ∀ y, ∃ z, (⨅ w : Z, f (y, w)) = f (y, z) ∧ ∀ w, f (y, z) ≤ f (y, w) :=
  ⟨Semicontinuity.lowerSemicontinuous_fiber_min hf, Semicontinuity.exists_fiber_min hf⟩

/-- ANNS Mini-Exercise I.3.11(ii), continuity of the point-to-set distance. -/
theorem mini_exercise_3_11_ii_continuous {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    Continuous (fun x => infDist x A) := continuous_infDist_pt A

/-- ANNS Mini-Exercise I.3.11(ii), the zero set for a nonempty closed subset. -/
theorem mini_exercise_3_11_ii_zero {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsClosed A) (hne : A.Nonempty) (x : X) : infDist x A = 0 ↔ x ∈ A :=
  (hA.mem_iff_infDist_zero hne).symm

/-- ANNS Mini-Exercise I.3.11(iii), with the range and separation values made explicit. -/
theorem mini_exercise_3_11_iii {X : Type*} [MetricSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hAB : Disjoint A B) :
    (∀ x, 0 < infDist x A + infDist x B) ∧
    Continuous (fun x => infDist x A / (infDist x A + infDist x B)) ∧
    (∀ x, infDist x A / (infDist x A + infDist x B) ∈ Icc (0 : ℝ) 1) ∧
    (∀ x ∈ A, infDist x A / (infDist x A + infDist x B) = 0) ∧
    (∀ x ∈ B, infDist x A / (infDist x A + infDist x B) = 1) := by
  have hpos : ∀ x, 0 < infDist x A + infDist x B := by
    intro x
    have hAn : 0 ≤ infDist x A := infDist_nonneg
    have hBn : 0 ≤ infDist x B := infDist_nonneg
    by_contra! h
    have hAz : infDist x A = 0 := by linarith
    have hBz : infDist x B = 0 := by linarith
    exact Set.disjoint_left.mp hAB ((hA.mem_iff_infDist_zero hneA).mpr hAz)
      ((hB.mem_iff_infDist_zero hneB).mpr hBz)
  refine ⟨hpos, (continuous_infDist_pt (s := A)).div
    ((continuous_infDist_pt (s := A)).add (continuous_infDist_pt (s := B)))
    (fun x => (hpos x).ne'), ?_, ?_, ?_⟩
  · intro x
    exact ⟨div_nonneg infDist_nonneg (hpos x).le,
      (div_le_one (hpos x)).mpr (le_add_of_nonneg_right infDist_nonneg)⟩
  · intro x hx
    simp [infDist_zero_of_mem hx]
  · intro x hx
    have hBz : infDist x B = 0 := infDist_zero_of_mem hx
    have hAn : infDist x A ≠ 0 := by simpa [hBz] using (hpos x).ne'
    simp [hBz, hAn]

end ANNS.ChapterI
