module

public import ANNS.ChapterIII.AffineLoci
public import ANNS.ChapterIII.OpenMarked

/-! # ANNS III.2.55 on affine domains in arbitrary dimension -/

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

section Real

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : J → Set E}

theorem domain_triangulable {e : X → E} (he : Topology.IsOpenEmbedding e) :
    Triangulable X := by
  obtain ⟨_,⟨T⟩⟩ := normed_open he.isOpen_range
  exact ⟨_,⟨along he.isEmbedding.toHomeomorph T⟩⟩

/-- The analytic subsets are detected by incidences with flats in one
global real or complex coordinate chart. The chart image is arbitrary. -/
theorem theorem_2_55_affine (h : IsComplexSpace R) {e : R.space → E}
    (he : Topology.IsOpenEmbedding e) (hf : ∀ i, Flat (F i)) (hl : LocallyFinite F)
    (ha : AnalyticSubset R A) {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j))
    (hs : Detected F e A) (hz : ∀ j, Detected F e ((vanishing R A).j '' B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  refine flat_family he hf hl (analytic_closed ha) hs
    (fun j => analytic_closed (IdealComparison.image_analytic _ (B j)
      (finite_vanishing h ha) (hb j))) hz ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

theorem theorem_2_55_discrete_domain (h : IsComplexSpace R) {e : R.space → E}
    (he : Topology.IsOpenEmbedding e) (ha : AnalyticSubset R A) (hd : IsDiscrete A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) :=
  theorem_2_55_discrete h (domain_triangulable he) ha hd hb

end Real

section Complex

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : J → AffineSubspace ℂ E}

theorem complex_affine_cells {e : X → E} (he : Topology.IsOpenEmbedding e)
    (hl : LocallyFinite (fun i => (F i : Set E))) :
    ∃ κ : Type, ∃ T : Triangulation X κ, ∀ i, OnFaces T (e ⁻¹' (F i : Set E)) := by
  let := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨_,T,ht⟩ := flat_cells he (fun i => Flat.complex (F i)) hl
  exact ⟨_,T,fun i => ht _ ((Flat.complex (F i)).closed.preimage he.continuous)
    (Detected.test i)⟩

theorem complex_affine_arrangement {V : Set E} (hv : IsOpen V)
    (P : Fin m → AffineSubspace ℂ E) :
    Triangulates (univ : Set V) (fun j => Subtype.val ⁻¹' (P j : Set E)) := by
  let := FiniteDimensional.trans ℝ ℂ E
  exact flat_arrangement hv.isOpenEmbedding_subtypeVal (fun j => Flat.complex (P j))

theorem complex_open {V : Set E} (hv : IsOpen V) : Triangulable V := by
  let := FiniteDimensional.trans ℝ ℂ E
  exact normed_open hv

end Complex
end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
