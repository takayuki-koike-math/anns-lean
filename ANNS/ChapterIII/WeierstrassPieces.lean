module

public import ANNS.ChapterIII.WeierstrassSemianalytic
public import ANNS.ChapterIII.WeierstrassBallSigns
public import ANNS.ChapterIII.WeierstrassOrderedCover
public import ANNS.ChapterIII.WeierstrassJunction

/-! # Compact semianalytic pieces with a closed nowhere dense junction

The cover is chosen before triangulating. Each piece, every other piece
and the junction can now be marked simultaneously near every point.
No global parametrization or common subdivision is presumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ComplexTangent

variable {X I J : Type} [TopologicalSpace X] {C : X → Chart X} {S : I → Set X}
    {U : J → Set X} {n : ℕ}

theorem CoordinateBall.semianalytic {A : Set X} (h : CoordinateBall C A) (ha : RealAtlas C n) :
    Semianalytic C A ∧ Semianalytic C (closure A) := by
  constructor <;> intro x <;> obtain ⟨L,hL,F,hF,he⟩ := h.tests ha x <;>
    refine ⟨L,hL,F,_,hF,he,?_⟩ <;> intro y hy z hz ht
  · exact hy.1.trans ((forall_congr' (fun i => (ht i).1)).trans hz.1.symm)
  exact hy.2.trans ((forall_congr' (fun i => (ht i).2)).trans hz.2.symm)

theorem ball_pieces (ha : RealAtlas C n) (hu : ∀ j, CoordinateBall C (U j))
    (ho : ∀ j, IsOpen (U j)) (hl : LocallyFinite U) (P : J → Set J) :
    (∀ j, Semianalytic C (closure (U j) \ (⋃ i ∈ P j, U i))) ∧
      Semianalytic C (⋃ j, frontier (U j)) := by
  let F := Sum.elim U (fun j => closure (U j))
  have hs : ∀ i, Semianalytic C (F i) := by
    rintro (j|j)
    · exact ((hu j).semianalytic ha).1
    exact ((hu j).semianalytic ha).2
  have hf : LocallyFinite F := PanelGluing.finite_range_sum hl hl.closure
  constructor
  · intro j
    apply semianalytic_detected hs hf
    intro y z e
    refine and_congr (e (.inr j)) (not_congr ?_)
    simp only [mem_iUnion]
    exact exists_congr (fun i => exists_congr fun _ => e (.inl i))
  apply semianalytic_detected hs hf
  intro y z e
  rw [mem_iUnion,mem_iUnion]
  apply exists_congr
  intro j
  rw [frontier,(ho j).interior_eq]
  exact and_congr (e (.inr j)) (not_congr (e (.inl j)))

/-- The pieces may be empty. All intersections and frontiers are
contained in a single semianalytic closed set of empty interior. -/
structure CompactPieces (C : X → Chart X) (O : X → Set X) (K : J → Set X) (M : Set X) : Prop where
  compact : ∀ j, IsCompact (K j)
  localFinite : LocallyFinite K
  cover : ∀ x, ∃ j, x ∈ K j
  small : ∀ j, ∃ x, K j ⊆ O x
  chart : ∀ j, ∃ p, K j ⊆ (C p).e.source
  piece : ∀ j, Semianalytic C (K j)
  closed : IsClosed M
  thin : interior M = ∅
  junction : Semianalytic C M
  overlap : ∀ j k, j ≠ k → K j ∩ K k ⊆ M
  boundary : ∀ j, frontier (K j) ⊆ M

variable [T2Space X] {O : X → Set X} {K : J → Set X} {M : Set X}

theorem compact_pieces [SecondCountableTopology X] (ha : RealAtlas C n)
    (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (K : J → Set X) (M : Set X), CompactPieces C O K M := by
  obtain ⟨J,c,U,hU,hc,hl,hk,hd,hu⟩ := coordinate_balls ha ho
  obtain ⟨P,K,M,he,hm,hK,hf,hcov,hM,hi,hb⟩ := ordered_cover hU hc hl hk
  obtain ⟨hp,hp'⟩ := ball_pieces ha hu hU hl P
  have hs (j : J) : K j ⊆ closure (U j) := by rw [he]; exact sdiff_subset
  refine ⟨J,c,K,M,hK,hf,hcov,?_,?_,?_,hM,?_,?_,hi,hb⟩
  · intro j
    obtain ⟨x,_,h⟩ := hd j
    exact ⟨x,(hs j).trans h⟩
  · intro j
    obtain ⟨p,_,_,h,_⟩ := hu j
    exact ⟨p,(hs j).trans h⟩
  · intro j
    rw [he]
    exact hp j
  · rw [hm]
    exact frontier_union_thin hU hl
  rw [hm]
  exact hp'

/-- One local ambient triangulation simultaneously marks all pieces,
their boundaries, the junction, and the original locally finite tests. -/
theorem CompactPieces.local_cells (h : CompactPieces C O K M) (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S)
    (x : X) {D : Set X} (hd : D ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧ ∃ κ : Type, ∃ T : Triangulation V κ,
      OnFaces T (Subtype.val ⁻¹' M) ∧
      (∀ j, OnFaces T (Subtype.val ⁻¹' K j) ∧ OnFaces T (Subtype.val ⁻¹' frontier (K j))) ∧
      ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  let A := Sum.elim (fun _ : Unit => M) (Sum.elim K S)
  have hf : LocallyFinite A := PanelGluing.finite_range_sum (locallyFinite_of_finite _)
    (PanelGluing.finite_range_sum h.localFinite hl)
  have he : ∀ i, Semianalytic C (A i) := by
    rintro (_|j|i)
    · exact h.junction
    · exact h.piece j
    exact hs i
  obtain ⟨V,hv,hx,hs',κ,T,ht⟩ := semianalytic_local_finite ha he hf x hd
  have mark (i) (hi : IsClosed (A i)) : OnFaces T (Subtype.val ⁻¹' A i) :=
    ⟨hi.preimage continuous_subtypeVal,fun e => (ht i e).mp⟩
  refine ⟨V,hv,hx,hs',κ,T,mark (.inl ()) h.closed,?_,fun i => mark (.inr (.inr i)) (hc i)⟩
  intro j
  have hj : OnFaces T (Subtype.val ⁻¹' K j) := mark (.inr (.inl j)) (h.compact j).isClosed
  refine ⟨hj,?_⟩
  rw [hv.isOpenMap_subtypeVal.preimage_frontier_eq_frontier_preimage continuous_subtypeVal]
  exact frontier_on_faces hj

theorem real_zero_pieces [SecondCountableTopology X] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) (hl : LocallyFinite S) (ho : ∀ x, O x ∈ 𝓝 x) :
    ∃ (J : Type) (_ : Countable J) (K : J → Set X) (M : Set X), CompactPieces C O K M ∧
      ∀ x, ∀ D ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧
        ∃ κ : Type, ∃ T : Triangulation V κ, OnFaces T (Subtype.val ⁻¹' M) ∧
          (∀ j, OnFaces T (Subtype.val ⁻¹' K j) ∧ OnFaces T (Subtype.val ⁻¹' frontier (K j))) ∧
          ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  obtain ⟨J,c,K,M,h⟩ := compact_pieces ha ho
  exact ⟨J,c,K,M,h,fun x _ hd => h.local_cells ha (fun i => semianalytic_zero (hs i))
    (fun i => realZero_closed ha.2.1 (hs i)) hl x hd⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
