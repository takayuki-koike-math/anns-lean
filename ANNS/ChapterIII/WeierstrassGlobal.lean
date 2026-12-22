module

public import ANNS.ChapterIII.WeierstrassCommonWeights

/-! # Global triangulation of locally finite closed semianalytic families -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {X I : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X}
    {K M : ℕ → Set X} {n : ℕ} {S : I → Set X}

theorem Bands.cells (h : Bands C K M) (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ i, OnFaces U (S i) := by
  let F : Option I → Set X := fun i => Option.elim i (⋃ i, M i) S
  have he : ∀ i, Semianalytic C (F i) := by
    rintro (_ | i)
    · exact h.semianalytic
    exact hs i
  have hd : ∀ i, IsClosed (F i) := by
    rintro (_ | i)
    · exact h.closed
    exact hc i
  have hf : LocallyFinite F := by
    intro x
    obtain ⟨D,hd',ht⟩ := hl x
    refine ⟨D,hd',((ht.image some).insert none).subset ?_⟩
    rintro (_ | i) hi
    · exact Or.inl rfl
    exact Or.inr ⟨i,hi,rfl⟩
  choose E tE mE dE f ι T ht using
    fun j => tracked_atlas_cells ha (h.compact j) (h.piece j) he hd hf
  let _ := tE
  let _ := mE
  let _ := dE
  choose V hv using fun j => Nested.subdivision (T j)
  have hw (i : ℕ) : CommonOn K M V i := by
    obtain ⟨κ,W,h₁,h₂⟩ := recovered_common (h.left i) (h.right i) ha (h.compact_seam i)
      (h.seam i) (ht i).1 (ht (i+1)).1 (ht i).2.1 (ht (i+1)).2.1
      (ht i).2.2.1 (ht (i+1)).2.2.1 (hv i) (hv (i+1))
    refine ⟨κ,W,?_⟩
    rintro j (rfl | rfl) s _
    · exact h₁ s
    exact h₂ s
  have hm (j : ℕ) := (ht j).2.2.2.2.2
  obtain ⟨κ,U,hu⟩ := h.glue T (fun j => hm j none) V hv hw
  exact ⟨κ,U,fun i => hu _ (fun j => hm j (some i))⟩

theorem semianalytic_global [SecondCountableTopology X] (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ i, OnFaces U (S i) := by
  obtain ⟨K,M,h⟩ := compact_bands ha
  exact h.cells ha hs hc hl

theorem real_zero_global [SecondCountableTopology X] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) (hl : LocallyFinite S) :
    ∃ c : CWComplex (univ : Set X), letI := c
      Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i) := by
  obtain ⟨κ,T,ht⟩ := semianalytic_global ha (fun i => semianalytic_zero (hs i))
    (fun i => realZero_closed ha.2.1 (hs i)) hl
  exact ⟨complex T,⟨structureOf T⟩,fun i => (ht i).adapted⟩

/-- The proposition used in the published statement, without extra hypotheses. -/
theorem real_triangulation : RealTriangulation := by
  intro X _ _ _ C n ha k S hs
  exact real_zero_global ha hs (locallyFinite_of_finite S)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
