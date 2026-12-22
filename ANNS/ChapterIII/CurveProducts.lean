module

public import ANNS.ChapterIII.FiniteProductCells
public import ANNS.ChapterIII.CurveNeighborhoods

/-! # ANNS III.2.55 for coordinate arrangements on products of curves

The curve may be noncompact, singular, disconnected or nonreduced.
The product may have arbitrarily high dimension. The arrangement is
specified by closed loci using coincidences and analytic coordinate tests.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

open Dimension

variable {J L : Type} [Finite J] {F : L → Set R.space}

theorem curve_products {P : J → LocRingSpC}
    (h : ∀ j, IsComplexSpace (P j)) (hd : ∀ j x, localDim (P j) x ≤ 1) :
    Triangulable (∀ j, (P j).space) := by
  let _ : ∀ j, T2Space (P j).space := fun j => (h j).hausdorff
  exact triangulable_pi (X := fun j => (P j).space) fun j =>
    complex_curve_triangulable (h j) (hd j)

theorem curve_power_cells (J : Type) [Finite J] (h : IsComplexSpace R)
    (hd : ∀ x, localDim R x ≤ 1) (hf : ∀ l, AnalyticSubset R (F l))
    (hl : LocallyFinite F) :
    ∃ κ : Type, ∃ U : Triangulation (J → R.space) κ,
      ∀ B, CoordinateLocus F B → OnFaces U B := by
  let := h.hausdorff
  obtain ⟨_,T,_,ht,_⟩ := complex_curve_subordinate h hd hf hl
    (V := fun _ => univ) (fun _ => Filter.univ_mem)
  exact coordinate_cells J (T := T.triangulation) fun l => OnFaces.of_subcomplex (ht l)

theorem curve_power_family (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    {S : Set (J → R.space)} {Z : Fin m → Set (J → R.space)}
    (hs : CoordinateLocus F S) (hz : ∀ j, CoordinateLocus F (Z j)) (he : ∀ j, Z j ⊆ S) :
    Triangulates S Z := by
  let := h.hausdorff
  obtain ⟨κ,U,hu⟩ := curve_power_cells J h hd hf hl
  exact (hu S hs).triangulates (fun j => hu _ (hz j)) he

theorem curve_collision_cells (J : Type) [Finite J] (h : IsComplexSpace R)
    (hd : ∀ x, localDim R x ≤ 1) :
    Triangulates (univ : Set (J → R.space))
      (fun _ : Fin 1 => {x : J → R.space | ¬ Injective x}) := by
  let := h.hausdorff
  exact curve_power_family (F := fun _ : Fin 0 => ∅) h hd (fun k => Fin.elim0 k)
    (locallyFinite_of_finite _) CoordinateLocus.top
    (fun _ => CoordinateLocus.fat_diagonal) (fun _ => subset_univ _)

theorem theorem_2_55_curve_power {P : LocRingSpC} {S : Set P.space}
    (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    (e : P.space ≃ₜ (J → R.space)) (hs : AnalyticSubset P S)
    {B : Fin m → Set (vanishing P S).base}
    (ha : CoordinateLocus F (e '' S))
    (hb : ∀ j, CoordinateLocus F (e '' ((vanishing P S).j '' B j))) :
    Triangulates S (fun j => (vanishing P S).j '' B j) := by
  let := h.hausdorff
  let := e.symm.t2Space
  obtain ⟨κ,U,hu⟩ := curve_power_cells J h hd hf hl
  have pull {Z : Set P.space} (hz : CoordinateLocus F (e '' Z)) : OnFaces (along e U) Z := by
    simpa only [e.injective.preimage_image] using (hu _ hz).preimage e
  refine (pull ha).triangulates (fun j => pull (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing hs).le y.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
