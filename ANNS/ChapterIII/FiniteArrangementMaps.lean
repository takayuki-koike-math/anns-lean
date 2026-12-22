module

public import ANNS.ChapterIII.FiniteLiftCounts
public import ANNS.ChapterIII.EmbeddedArrangements

/-! # III.2.55 via incidence tests for the fiber counts of a finite open map

All tests take place downstairs. The chosen analytic subsets of the
vanishing space may select individual branches upstairs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

open FiniteLift ComplexGeometry.AnalyticGeometry

variable {X Y E J ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} {F : J → Set E} {e : Y → E}

/-- Equal incidence data imply equal values of a natural-number function. -/
def CountDetected {Y : Type} (F : J → Set E) (e : Y → E) (d : Y → ℕ) : Prop :=
  ∀ y z, (∀ i, e y ∈ F i ↔ e z ∈ F i) → d y = d z

theorem CountDetected.shared {T : Triangulation Y ι} {d : Y → ℕ}
    (hd : CountDetected F e d) (ht : ∀ j, OnFaces T (e ⁻¹' F j))
    {y z : Y} (h : Shared T y z) : d y = d z :=
  hd y z (fun j => ⟨(ht j).shared h,(ht j).shared h.symm⟩)

variable [T2Space X] [T2Space Y]

theorem detected_lift {T : Triangulation Y ι} (ht : ∀ j, OnFaces T (e ⁻¹' F j))
    (hp : IsProperMap p) (ho : IsOpenMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hd : CountDetected F e (fun y => (p ⁻¹' {y}).ncard)) :
    ∃ U : Triangulation X (Finset ι × X), ∀ A : Set X, IsClosed A →
      CountDetected F e (fun y => (A ∩ p ⁻¹' {y}).ncard) → OnFaces U A := by
  obtain ⟨U,hu⟩ := count_cells hp ho hf (T := T) (fun h => hd.shared ht h)
  exact ⟨U,fun _ ha hc => hu _ ha (fun h => hc.shared ht h)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- No triangulation is an argument of this result. -/
theorem finite_flat_cells (he : IsOpenEmbedding e) (hF : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (hp : IsProperMap p) (ho : IsOpenMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hd : CountDetected F e (fun y => (p ⁻¹' {y}).ncard)) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ A : Set X, IsClosed A →
      CountDetected F e (fun y => (A ∩ p ⁻¹' {y}).ncard) → OnFaces U A := by
  obtain ⟨κ,T,ht⟩ := flat_cells he hF hl
  obtain ⟨U,hu⟩ := detected_lift (T := T) (fun j =>
    ht _ ((hF j).closed.preimage he.continuous) (Detected.test j)) hp ho hf hd
  exact ⟨_,U,hu⟩

end ANNS.ChapterIII.Triangulations

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed Triangulations

/-- The finite map may branch. Only its target has an open coordinate embedding. -/
theorem theorem_2_55_finite_arrangement {R : LocRingSpC} {m : ℕ} {A : Set R.space}
    {E J Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] {e : Y → E} {F : J → Set E} {p : R.space → Y}
    (h : IsComplexSpace R) (he : IsOpenEmbedding e) (hF : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (hp : IsProperMap p) (ho : IsOpenMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hd : CountDetected F e (fun y => (p ⁻¹' {y}).ncard))
    (ha : AnalyticSubset R A) {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (da : CountDetected F e (fun y => (A ∩ p ⁻¹' {y}).ncard))
    (db : ∀ j, CountDetected F e (fun y =>
      ((vanishing R A).j '' B j ∩ p ⁻¹' {y}).ncard)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  let := h.hausdorff
  let := he.isEmbedding.t2Space
  obtain ⟨_,U,hu⟩ := finite_flat_cells he hF hl hp ho hf hd
  refine (hu _ (analytic_closed ha) da).triangulates (fun j =>
    hu _ (analytic_closed (IdealComparison.image_analytic _ (B j)
      (finite_vanishing h ha) (hb j))) (db j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
