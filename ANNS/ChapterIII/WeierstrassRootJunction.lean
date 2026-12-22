module

public import ANNS.ChapterIII.WeierstrassAlgebraicOrder
public import ANNS.ChapterIII.WeierstrassBandOrder

/-! # Gluing when differences on one side satisfy polynomial relations over the other -/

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

variable {X : Type} [TopologicalSpace X] {C : X → Chart X}
    {K M : ℕ → Set X} {ι : ℕ → Type}

/-- The integer indexing a root may change. Continuity is supplied by
the two original triangulations. Neither side has to be analytic in the atlas. -/
def Bands.Roots (h : Bands C K M) (T : ∀ j, Triangulation (K j) (ι j)) (i : ℕ) : Prop :=
  ∃ (s : Finset (ι i)) (t : Finset (ι (i+1))),
    (∀ x, Set.inclusion (h.left i) x ∈ core (T i) s) ∧
    (∀ x, Set.inclusion (h.right i) x ∈ core (T (i+1)) t) ∧
    RootOrders (coords (T i) s ∘ Set.inclusion (h.left i)) (T (i+1)) t (Set.inclusion (h.right i))

theorem Bands.by_roots (h : Bands C K M) (T : ∀ j, Triangulation (K j) (ι j))
    (V : ∀ j, Triangulation (K j) (Finset (ι j))) (hv : ∀ j, Nested.Subdivides (T j) (V j))
    (i : ℕ) (hi : OnFaces (T i) (Subtype.val ⁻¹' M i))
    (ho : h.Roots T i) : CommonOn K M V i := by
  let _ := isCompact_iff_compactSpace.mp (h.compact_seam i)
  have he : range (Set.inclusion (h.left i)) = (Subtype.val : K i → X) ⁻¹' M i := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    exact fun hx => ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩
  rw [← he] at hi
  obtain ⟨s,t,hs,ht,hr⟩ := ho
  have hf : Continuous (coords (T i) s ∘ Set.inclusion (h.left i)) :=
    (core_embedding (T i) s).continuous.comp
      ((IsEmbedding.inclusion (h.left i)).continuous.subtype_mk hs)
  have hc := hr.control hf (IsEmbedding.inclusion (h.right i)).continuous ht
  obtain ⟨κ,W,hw⟩ := Controls.refine hs hc (IsEmbedding.inclusion (h.left i)) hi (hv i)
  refine ⟨κ,W,?_⟩
  rintro j (rfl | rfl) u _
  · exact trace_shared (h.left _) (fun e => (hw e).1) u
  exact trace_shared (h.right i) (fun e => (hw e).2.subdivision (hv _)) u

theorem Bands.glue_roots [T2Space X] (h : Bands C K M)
    (T : ∀ j, Triangulation (K j) (ι j))
    (ht : ∀ j, OnFaces (T j) (Subtype.val ⁻¹' (⋃ i, M i)))
    (hi : ∀ i, OnFaces (T i) (Subtype.val ⁻¹' M i))
    (hr : ∀ i, h.Roots T i) :
    ∃ κ : Type, ∃ U : Triangulation X κ, ∀ A : Set X,
      (∀ j, OnFaces (T j) (Subtype.val ⁻¹' A)) → OnFaces U A := by
  choose V hv using fun j => Nested.subdivision (T j)
  exact h.glue T ht V hv (fun i => h.by_roots T V hv i (hi i) (hr i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
