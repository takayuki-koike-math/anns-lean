module

public import ANNS.ChapterIII.FiniteArrangementMaps
public import ANNS.ChapterIII.DiagonalPowerArrangements

/-! # The open-simplex conclusion of RealTriangulation in two classes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open Triangulations Underlying CWBridge

variable {X : Type} [TopologicalSpace X] {C : X → Chart X} {n k : ℕ} {S : Fin k → Set X}

/-- Closedness already follows from the local equations in centered charts. -/
theorem realZero_closed {Z : Set X} (hc : ∀ x, x ∈ (C x).e.source) (h : RealZero C Z) :
    IsClosed Z := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨f,hf,he⟩ := h x
  have hn : f ((C x).e x) ≠ 0 := mt he.self_of_nhds.mpr hx
  have ht : ContinuousAt (fun y => f ((C x).e y)) x :=
    hf.continuousAt.comp ((C x).e.continuousAt (hc x))
  filter_upwards [he,ht.eventually_ne hn] with y hy hne
  exact mt hy.mp hne

theorem realZero_finite_map [T2Space X] {Y E J : Type} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : J → Set E} {p : X → Y} {e : Y → E}
    (ha : RealAtlas C n) (hs : ∀ j, RealZero C (S j))
    (he : IsOpenEmbedding e) (hF : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (hp : IsProperMap p) (ho : IsOpenMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hd : CountDetected F e (fun y => (p ⁻¹' {y}).ncard))
    (hm : ∀ j, CountDetected F e (fun y => (S j ∩ p ⁻¹' {y}).ncard)) :
    ∃ c : Topology.CWComplex (univ : Set X), letI := c
      Nonempty (Cells.Structure X) ∧ ∀ j, Adapted (S j) := by
  let := he.isEmbedding.t2Space
  obtain ⟨_,T,ht⟩ := finite_flat_cells he hF hl hp ho hf hd
  exact ⟨complex T,⟨structureOf T⟩,fun j =>
    (ht _ (realZero_closed ha.2.1 (hs j)) (hm j)).adapted⟩

theorem realZero_diagonal_powers {I J : Type} [Fintype I] {d : I → ℕ}
    {F : J → Set (I → ℂ)} {e : X → (I → ℂ)}
    (ha : RealAtlas C n) (hs : ∀ j, RealZero C (S j))
    (he : IsOpenEmbedding e) (hd : ∀ i, 0 < d i)
    (hf : ∀ j, Flat (F j)) (hl : LocallyFinite F)
    (hm : ∀ j, Detected F (DiagonalPower.power d ∘ e) (S j)) :
    ∃ c : Topology.CWComplex (univ : Set X), letI := c
      Nonempty (Cells.Structure X) ∧ ∀ j, Adapted (S j) := by
  let := he.isEmbedding.t2Space
  obtain ⟨_,T,ht⟩ := DiagonalPower.domain_cells he hd hf hl
  exact ⟨complex T,⟨structureOf T⟩,fun j =>
    (ht _ (realZero_closed ha.2.1 (hs j)) (hm j)).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
