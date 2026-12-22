module

public import ANNS.ChapterIII.WeierstrassBands
public import ANNS.ChapterIII.WeierstrassTraceRules

/-! # From independent common subdivisions of neighboring bands to one global triangulation -/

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

def CommonOn (K M : ℕ → Set X) (V : ∀ j, Triangulation (K j) (ι j)) (i : ℕ) : Prop :=
  ∃ κ : Type, ∃ W : Triangulation (M i) κ, ∀ j, j = i ∨ j = i+1 →
    ∀ s ∈ (V j).complex.faces, OnFaces W (Trace (M i) (K j) (V j) s)

theorem Bands.refine_pair (h : Bands C K M) (ha : RealAtlas C n)
    (V : ∀ j, Triangulation (K j) (ι j)) (i : ℕ)
    (hr : ∀ j, j = i ∨ j = i+1 → ∀ s ∈ (V j).complex.faces,
      TraceRule C (M i) (Trace (M i) (K j) (V j) s)) : CommonOn K M V i := by
  let F : Finset ℕ := {i,i+1}
  have hf (j : ℕ) : j ∈ F ↔ j = i ∨ j = i+1 := by simp [F]
  obtain ⟨κ,W,_,_,hw⟩ := compact_common_faces (K := fun j : ↥F => K j.val)
    (ι := fun j => ι j.val) ha (h.compact_seam i) (h.seam i)
    (fun j => h.compact j.val) (fun j => V j.val)
    (fun j => hr j.val ((hf _).mp j.property))
  exact ⟨κ,W,fun j hj => hw ⟨j,(hf j).mpr hj⟩⟩

theorem Bands.glue (h : Bands C K M)
    (T : ∀ j, Triangulation (K j) (ι j))
    (ht : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' (⋃ i, M i)))
    (V : ∀ j, Triangulation (K j) (Finset (ι j)))
    (hv : ∀ j, Nested.Subdivides (T j) (V j))
    (hw : ∀ i, CommonOn K M V i) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ A : Set X,
      (∀ j, OnFaces (T j) (Subtype.val ⁻¹' A)) → OnFaces U A := by
  unfold CommonOn at hw
  choose κ W he using hw
  obtain ⟨R,hr⟩ := disjoint_union_cells h.finite_seam (fun i => (h.compact_seam i).isClosed)
    (fun hne => h.disjoint hne) W
  have hs (j) (s) (hs : s ∈ (V j).complex.faces) :
      OnFaces R (Trace (⋃ i, M i) (K j) (V j) s) := by
    apply hr
    intro i
    by_cases hj : j = i ∨ j = i+1
    · exact he i j hj s hs
    have e : Trace (M i) (K j) (V j) s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨y,_,hy⟩
      exact hj (h.touches x.property (show x.val ∈ K j by rw [← hy]; exact y.property))
    change OnFaces (W i) (Trace (M i) (K j) (V j) s)
    rw [e]
    exact OnFaces.empty
  obtain ⟨U,_,hu⟩ := glue_subdivision h.localFinite h.cover h.compact h.closed h.overlap
    T ht V hv R hs
  exact ⟨_,U,hu⟩

theorem Bands.marked (h : Bands C K M) (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ (ι : ℕ → Type) (T : ∀ j, Triangulation (K j) (ι j)), ∀ j,
      OnFaces (T j) (Subtype.val ⁻¹' (⋃ i, M i)) ∧ ∀ i, OnFaces (T j) (Subtype.val ⁻¹' S i) := by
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
  choose ι T ht using fun j => compact_atlas_cells ha (h.compact j) (h.piece j) he hd hf
  exact ⟨ι,T,fun j => ⟨(ht j).2.2 none,fun i => (ht j).2.2 (some i)⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
