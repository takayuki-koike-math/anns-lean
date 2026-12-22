module

public import ANNS.ChapterIII.WeierstrassCompactAround

/-! # A compact exhaustion with disjoint semianalytic interfaces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

open TopologicalSpace

variable {X : Type} [TopologicalSpace X] {C : X → Chart X} {n : ℕ} {K M : ℕ → Set X}

/-- Each interface is contained in both neighbors and no other piece. -/
structure Bands (C : X → Chart X) (K M : ℕ → Set X) : Prop where
  compact : ∀ j, IsCompact (K j)
  localFinite : LocallyFinite K
  cover : ∀ x, ∃ j, x ∈ K j
  piece : ∀ j, Semianalytic C (K j)
  seam : ∀ j, Semianalytic C (M j)
  compact_seam : ∀ j, IsCompact (M j)
  frontier : ∀ j, ∃ U : Set X, IsOpen U ∧ M j = frontier U
  adjacent : ∀ j, M j = K j ∩ K (j+1)
  separate : ∀ j k, j + 1 < k → Disjoint (K j) (K k)

theorem Bands.finite_seam (h : Bands C K M) : LocallyFinite M :=
  h.localFinite.subset (fun j => by rw [h.adjacent]; exact inter_subset_left)

theorem Bands.touches (h : Bands C K M) {i j : ℕ} {x : X}
    (hx : x ∈ M i) (hx' : x ∈ K j) : j = i ∨ j = i+1 := by
  rw [h.adjacent] at hx
  by_contra e
  by_cases hlt : j < i
  · exact disjoint_left.mp (h.separate j (i+1) (by omega)) hx' hx.2
  exact disjoint_left.mp (h.separate i j (by omega)) hx.1 hx'

theorem Bands.disjoint (h : Bands C K M) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (M i) (M j) := by
  apply disjoint_left.mpr
  intro x hx hy
  rw [h.adjacent] at hy
  have h₁ := h.touches hx hy.1
  have h₂ := h.touches hx hy.2
  omega

theorem Bands.overlap (h : Bands C K M) (i j : ℕ) (hne : i ≠ j) :
    K i ∩ K j ⊆ ⋃ k, M k := by
  intro x hx
  rcases lt_or_gt_of_ne hne with hl | hl
  · by_cases he : j = i+1
    · subst j
      exact mem_iUnion.mpr ⟨i,by rwa [h.adjacent]⟩
    exact (disjoint_left.mp (h.separate i j (by omega)) hx.1 hx.2).elim
  by_cases he : i = j+1
  · subst i
    exact mem_iUnion.mpr ⟨j,by rw [h.adjacent]; exact ⟨hx.2,hx.1⟩⟩
  exact (disjoint_left.mp (h.separate j i (by omega)) hx.2 hx.1).elim

variable [T2Space X]

theorem Bands.closed (h : Bands C K M) : IsClosed (⋃ j, M j) :=
  h.finite_seam.isClosed_iUnion (fun j => (h.compact_seam j).isClosed)

omit [T2Space X] in
theorem Bands.semianalytic (h : Bands C K M) : Semianalytic C (⋃ j, M j) := by
  apply semianalytic_detected h.seam h.finite_seam
  intro x y e
  simp only [mem_iUnion]
  exact exists_congr e

theorem compact_bands [SecondCountableTopology X] (ha : RealAtlas C n) :
    ∃ K M : ℕ → Set X, Bands C K M := by
  let _ := real_atlas_locally_compact ha
  let D := CompactExhaustion.choice X
  choose U ho hu hd hc hs ht using fun j => compact_ball_union ha
    (D.isCompact j) isOpen_interior (D.subset_interior_succ j)
  have hn {i j : ℕ} (h : i < j) : closure (U i) ⊆ U j :=
    (hd i).trans (interior_subset.trans ((D.subset h).trans (hu j)))
  let V (j : ℕ) := ⋃ i : Fin j, U i.val
  let K (j : ℕ) := closure (U j) \ V j
  let M (j : ℕ) := closure (U j) \ U j
  have hex (x : X) : ∃ j, x ∈ U j := by
    obtain ⟨j,hj⟩ := D.exists_mem x
    exact ⟨j,hu _ hj⟩
  have hv (j : ℕ) : IsOpen (V j) := isOpen_iUnion fun i => ho i.val
  refine ⟨K,M,fun j => (hc j).diff (hv j),?_,?_,fun j => semianalytic_sdiff (ht j)
      (semianalytic_union (fun i : Fin j => hs i.val)),fun j => semianalytic_sdiff (ht j) (hs j),
      fun j => (hc j).diff (ho j),fun j => ⟨U j,ho j,by rw [frontier,(ho j).interior_eq]⟩,
      ?_,?_⟩
  · intro x
    obtain ⟨j,hj⟩ := hex x
    refine ⟨U j,(ho j).mem_nhds hj,(Set.finite_Iic j).subset ?_⟩
    rintro k ⟨y,hy,hy'⟩
    exact le_of_not_gt (fun hk => hy.2 (mem_iUnion.mpr ⟨⟨j,hk⟩,hy'⟩))
  · intro x
    let j := Nat.find (hex x)
    refine ⟨j,subset_closure (Nat.find_spec (hex x)),?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact Nat.find_min (hex x) i.isLt hi
  · intro j
    ext x
    constructor
    · intro hx
      have h : x ∉ V (j+1) := by
        intro h'
        obtain ⟨i,hi⟩ := mem_iUnion.mp h'
        rcases (show i.val ≤ j from Nat.le_of_lt_succ i.isLt).eq_or_lt with he|he
        · exact hx.2 (he ▸ hi)
        exact hx.2 (hn he (subset_closure hi))
      refine ⟨⟨hx.1,?_⟩,subset_closure (hn j.lt_succ_self hx.1),h⟩
      intro he
      obtain ⟨i,hi⟩ := mem_iUnion.mp he
      exact h (mem_iUnion.mpr ⟨i.castSucc,hi⟩)
    intro hx
    exact ⟨hx.1.1,fun h => hx.2.2 (mem_iUnion.mpr ⟨⟨j,j.lt_succ_self⟩,h⟩)⟩
  intro j k hjk
  exact disjoint_left.mpr fun _ hx hy =>
    hy.2 (mem_iUnion.mpr ⟨⟨j+1,hjk⟩,hn j.lt_succ_self hx.1⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
