module

public import ANNS.ChapterIII.WeierstrassOrderTransfer
public import ANNS.ChapterIII.WeierstrassBandReduction

/-! # A one-sided order criterion on the original, unsubdivided bands -/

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

variable {X I : Type} [TopologicalSpace X] [T2Space X] {C : X → Chart X}
    {K M : ℕ → Set X} {ι : ℕ → Type} {S : I → Set X} {n : ℕ}

omit [T2Space X] in
theorem trace_shared {A B : Set X} (h : A ⊆ B) {κ τ : Type}
    {W : Triangulation A κ} {V : Triangulation B τ}
    (ht : ∀ {x y}, Shared W x y → Shared V (Set.inclusion h x) (Set.inclusion h y))
    (s : Finset τ) : OnFaces W (Trace A B V s) := by
  have he : Trace A B V s = Set.inclusion h ⁻¹' patch V s := by
    ext x
    constructor
    · rintro ⟨u,hu,he⟩
      change Set.inclusion h x ∈ patch V s
      exact (show u = Set.inclusion h x from Subtype.ext he) ▸ hu
    exact fun hx => ⟨_,hx,rfl⟩
  rw [he]
  exact ⟨(patch_mark _ _).closed.preimage (IsEmbedding.inclusion h).continuous,
    fun e => (patch_mark _ _).shared (ht e)⟩

omit [T2Space X] in
theorem Bands.left (h : Bands C K M) (i : ℕ) : M i ⊆ K i := by
  rw [h.adjacent]
  exact inter_subset_left

omit [T2Space X] in
theorem Bands.right (h : Bands C K M) (i : ℕ) : M i ⊆ K (i+1) := by
  rw [h.adjacent]
  exact inter_subset_right

def Bands.Orders (h : Bands C K M) (T : ∀ j, Triangulation (K j) (ι j)) (i : ℕ) : Prop :=
  OrderTransfer (T i) (Set.inclusion (h.left i)) (fun x y =>
    SameOrder (T (i+1)) (Set.inclusion (h.right i) x) (Set.inclusion (h.right i) y))

omit [T2Space X] in
theorem Bands.by_order (h : Bands C K M) (T : ∀ j, Triangulation (K j) (ι j))
    (V : ∀ j, Triangulation (K j) (Finset (ι j))) (hv : ∀ j, Nested.Subdivides (T j) (V j))
    (i : ℕ) (hi : OnFaces (T i) (Subtype.val ⁻¹' M i))
    (ho : h.Orders T i) : CommonOn K M V i := by
  let _ := isCompact_iff_compactSpace.mp (h.compact_seam i)
  have he : range (Set.inclusion (h.left i)) = (Subtype.val : K i → X) ⁻¹' M i := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    exact fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  rw [← he] at hi
  obtain ⟨κ,W,hw⟩ := OrderTransfer.refine ho (IsEmbedding.inclusion (h.left i)) hi (hv i)
  refine ⟨κ,W,?_⟩
  rintro j (rfl | rfl) s _
  · exact trace_shared (h.left _) (fun e => (hw e).1) s
  exact trace_shared (h.right i) (fun e => (hw e).2.subdivision (hv _)) s

theorem Bands.mark_all (h : Bands C K M) (ha : RealAtlas C n)
    (hs : ∀ i, Semianalytic C (S i)) (hc : ∀ i, IsClosed (S i)) (hl : LocallyFinite S) :
    ∃ (ι : ℕ → Type) (T : ∀ j, Triangulation (K j) (ι j)), ∀ j,
      OnFaces (T j) (Subtype.val ⁻¹' (⋃ i, M i)) ∧
      (∀ i, OnFaces (T j) (Subtype.val ⁻¹' M i)) ∧ ∀ i, OnFaces (T j) (Subtype.val ⁻¹' S i) := by
  let F := Sum.elim S M
  have he : ∀ i, Semianalytic C (F i) := by
    rintro (i | i)
    · exact hs i
    exact h.seam i
  have hd : ∀ i, IsClosed (F i) := by
    rintro (i | i)
    · exact hc i
    exact (h.compact_seam i).isClosed
  obtain ⟨ι,T,ht⟩ := h.marked ha he hd (PanelGluing.finite_range_sum hl h.finite_seam)
  exact ⟨ι,T,fun j => ⟨(ht j).1,fun i => (ht j).2 (.inr i),fun i => (ht j).2 (.inl i)⟩⟩

theorem real_zero_order [SecondCountableTopology X] [Finite I] (ha : RealAtlas C n)
    (hs : ∀ i, RealZero C (S i)) :
    ∃ (K M : ℕ → Set X) (h : Bands C K M) (ι : ℕ → Type)
      (T : ∀ j, Triangulation (K j) (ι j)),
      (∀ j, Finite (T j).complex.faces ∧ (∀ i, OnFaces (T j) (Subtype.val ⁻¹' M i)) ∧
        ∀ i, OnFaces (T j) (Subtype.val ⁻¹' S i)) ∧
      ((∀ i, h.Orders T i) →
        ∃ c : CWComplex (univ : Set X), letI := c
          Nonempty (Cells.Structure X) ∧ ∀ i, Adapted (S i)) := by
  obtain ⟨K,M,h⟩ := compact_bands ha
  obtain ⟨ι,T,ht⟩ := h.mark_all ha (fun i => semianalytic_zero (hs i))
    (fun i => realZero_closed ha.2.1 (hs i)) (locallyFinite_of_finite S)
  refine ⟨K,M,h,ι,T,?_,?_⟩
  · intro j
    let _ := isCompact_iff_compactSpace.mp (h.compact j)
    exact ⟨(T j).finite_faces,(ht j).2⟩
  intro ho
  choose V hv using fun j => Nested.subdivision (T j)
  obtain ⟨κ,U,hu⟩ := h.glue T (fun j => (ht j).1) V hv
    (fun i => h.by_order T V hv i ((ht i).2.1 i) (ho i))
  exact ⟨complex U,⟨structureOf U⟩,fun i => (hu (S i) (fun j => (ht j).2.2 i)).adapted⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
