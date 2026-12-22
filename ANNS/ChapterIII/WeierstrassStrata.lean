module

public import ANNS.ChapterIII.WeierstrassCounts
public import ANNS.ChapterIII.WeierstrassCurveBase
public import ANNS.ChapterIII.WeierstrassRealBase
public import ANNS.ChapterIII.WeierstrassRealSheets

/-! # Stratifying the projection in one lower dimension

A single family of (number of cuts + 1) × (degree + 1) equations
detects all counts. The top determinant for the unit weight detects
the multiple-root locus. Exact count strata need not be closed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open ANNS.SimplicialStars Set
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {V I ι : Type} {n d : ℕ}

def family (U : Set V) (a : V → Fin n → ℂ) (y : U) : Fin n → ℂ := a y.val

def marks (U : Set V) (b : I → Fin d → V → ℂ) (i : I) (j : Fin d) (y : U) : ℂ :=
  b i j y.val

theorem fewer_iff (a : V → Fin n → ℂ) (b : I → Fin d → V → ℂ) (y : V) :
    ((proj a) ⁻¹' {y}).ncard < n ↔ test a b (none,Fin.last n) y = 0 := by
  let z := roots (a y)
  let q : ℂ → ℂ := fun _ => 1
  rw [total_count]
  change (active z q).card < n ↔ (hankel z q n).det = 0
  constructor
  · exact fun h => by_contra fun he => (not_lt_of_ge (det_bound z q n he)) h
  intro h
  exact lt_of_le_of_ne (active_bound z q) fun he => det_active z q (by rwa [he])

variable {a : V → Fin n → ℂ} {b : I → Fin d → V → ℂ} {U : Set V}

theorem reduce_tests [TopologicalSpace V] {T : Triangulation U ι}
    (h : ∀ t, OnFaces T {y : U | test a b t y.val = 0}) :
    OnFaces T {y | ((proj (family U a)) ⁻¹' {y}).ncard < n} ∧
    Stratifies (family U a) (marks U b) T := by
  have ht : ∀ t, OnFaces T {y | test (family U a) (marks U b) t y = 0} := by
    rintro ⟨_ | i,k⟩
    · exact h (none,k)
    · exact h (some i,k)
  refine ⟨?_,stratifies_of_tests ht⟩
  have he : {y | ((proj (family U a)) ⁻¹' {y}).ncard < n} =
      {y | test (family U a) (marks U b) (none,Fin.last n) y = 0} :=
    Set.ext (fun y => fewer_iff _ _ y)
  rw [he]
  exact ht _

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem analytic_tests (ha : ∀ i, AnalyticOnNhd 𝕜 (fun t => a t i) U)
    (hb : ∀ i j, AnalyticOnNhd 𝕜 (b i j) U) (s : Option I × Fin (n+1)) :
    AnalyticOnNhd 𝕜 (test a b s) U :=
  fun y hy => analytic_test (fun i => ha i y hy) (fun i j => hb i j y hy) s

theorem lift_domain {T : Triangulation U ι}
    (ha : ∀ i, AnalyticOnNhd 𝕜 (fun t => a t i) U) (hb : ∀ i j, AnalyticOnNhd 𝕜 (b i j) U)
    (h : Stratifies (family U a) (marks U b) T) :
    ∃ κ : Type, ∃ R : Triangulation (locus (family U a)) κ,
      ∀ i, OnFaces R (cut (family U a) (marks U b) i) := by
  refine ⟨_,h.lift (continuous_pi fun i => continuous_iff_continuousAt.mpr fun y =>
    (ha i y.val y.property).continuousAt.comp continuous_subtypeVal.continuousAt) ?_⟩
  exact fun i j => continuous_iff_continuousAt.mpr fun y =>
    (hb i j y.val y.property).continuousAt.comp continuous_subtypeVal.continuousAt

variable [Finite I]

theorem complex_strata {U : Set ℂ} {a : ℂ → Fin n → ℂ} {b : I → Fin d → ℂ → ℂ}
    (hu : IsOpen U) (ha : ∀ i, AnalyticOnNhd ℂ (fun t => a t i) U)
    (hb : ∀ i j, AnalyticOnNhd ℂ (b i j) U) :
    ∃ ι : Type, ∃ T : Triangulation U ι,
      OnFaces T {y | ((proj (family U a)) ⁻¹' {y}).ncard < n} ∧
      Stratifies (family U a) (marks U b) T := by
  obtain ⟨ι,T,h⟩ := curve_base hu _ (analytic_tests ha hb)
  exact ⟨ι,T,reduce_tests h⟩

theorem real_strata {U : Set ℝ} {a : ℝ → Fin n → ℂ} {b : I → Fin d → ℝ → ℂ}
    (hu : IsOpen U) (ha : ∀ i, AnalyticOnNhd ℝ (fun t => a t i) U)
    (hb : ∀ i j, AnalyticOnNhd ℝ (b i j) U) :
    ∃ ι : Type, ∃ T : Triangulation U ι,
      OnFaces T {y | ((proj (family U a)) ⁻¹' {y}).ncard < n} ∧
      Stratifies (family U a) (marks U b) T := by
  obtain ⟨ι,T,h⟩ := real_base hu _ (analytic_tests ha hb)
  exact ⟨ι,T,reduce_tests h⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
