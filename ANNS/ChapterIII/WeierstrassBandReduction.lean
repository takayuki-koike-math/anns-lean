module

public import ANNS.ChapterIII.WeierstrassBandGluing

/-! # Two finite families of closed faces on each compact interface -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

open Relative

variable {X I : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X} {n : ℕ}
    {K M : ℕ → Set X} {ι : ℕ → Type} {S : I → Set X}

theorem Bands.glue_signs (h : Bands C K M) (ha : RealAtlas C n)
    (T : ∀ j, Triangulation (K j) (ι j))
    (ht : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' (⋃ i, M i)))
    (V : ∀ j, Triangulation (K j) (Finset (ι j)))
    (hv : ∀ j, Nested.Subdivides (T j) (V j))
    (hr : ∀ i j, j = i ∨ j = i+1 → ∀ s ∈ (V j).complex.faces,
      TraceRule C (M i) (Trace (M i) (K j) (V j) s)) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ A : Set X,
      (∀ j, OnFaces (T j) (Subtype.val ⁻¹' A)) → OnFaces U A :=
  h.glue T ht V hv (fun i => h.refine_pair ha V i (hr i))

/-- All pieces, both subdivisions adjacent to each compact interface,
and their finiteness are constructed here. Only the common refinements
of the two families on individual interfaces remain in the implication. -/
theorem band_reduction [SecondCountableTopology X] (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ (K M : ℕ → Set X), Bands C K M ∧
      ∃ (ι : ℕ → Type) (T : ∀ j, Triangulation (K j) (ι j))
        (V : ∀ j, Triangulation (K j) (Finset (ι j))),
        (∀ j, Finite (T j).complex.faces ∧ Finite (V j).complex.faces ∧
          Nested.Subdivides (T j) (V j) ∧ OnFaces (T j) (Subtype.val ⁻¹' (⋃ i, M i)) ∧
          ∀ i, OnFaces (T j) (Subtype.val ⁻¹' S i)) ∧
        ((∀ i, CommonOn K M V i) →
          ∃ κ : Type, ∃ U : Triangulation X κ, ∀ i, OnFaces U (S i)) := by
  obtain ⟨K,M,h⟩ := compact_bands ha
  obtain ⟨ι,T,ht⟩ := h.marked ha hs hc hl
  choose V hv using fun j => Nested.subdivision (T j)
  refine ⟨K,M,h,ι,T,V,?_,?_⟩
  · intro j
    let _ := isCompact_iff_compactSpace.mp (h.compact j)
    exact ⟨(T j).finite_faces,(V j).finite_faces,hv j,ht j⟩
  intro hw
  obtain ⟨κ,U,hu⟩ := h.glue T (fun j => (ht j).1) V hv hw
  exact ⟨κ,U,fun i => hu _ (fun j => (ht j).2 i)⟩

theorem real_zero_bands [SecondCountableTopology X] [Finite I] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) :
    ∃ (K M : ℕ → Set X), Bands C K M ∧
      ∃ (ι : ℕ → Type) (V : ∀ j, Triangulation (K j) (ι j)),
        (∀ j, Finite (V j).complex.faces ∧ ∀ i, OnFaces (V j) (Subtype.val ⁻¹' S i)) ∧
        ((∀ i, CommonOn K M V i) →
          ∃ c : CWComplex (univ : Set X), letI := c
            Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i)) := by
  obtain ⟨K,M,h,ι,T,V,ht,hg⟩ := band_reduction ha (fun i => semianalytic_zero (hs i))
    (fun i => realZero_closed ha.2.1 (hs i)) (locallyFinite_of_finite S)
  refine ⟨K,M,h,fun j => Finset (ι j),V,?_,?_⟩
  · intro j
    obtain ⟨_,hf,hv,_,hu⟩ := ht j
    exact ⟨hf,fun i => ⟨(hu i).closed,fun e => (hu i).shared (hv.shared e)⟩⟩
  intro hw
  obtain ⟨κ,U,hu⟩ := hg hw
  exact ⟨complex U,⟨structureOf U⟩,fun i => (hu i).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
