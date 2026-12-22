module

public import ANNS.ChapterIII.WeierstrassRecoveredPair
public import ANNS.ChapterIII.WeierstrassBandOrder

/-! # A common subdivision of the two flags on every compact interface -/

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

variable {X D E F G : Type} [TopologicalSpace X] [TopologicalSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem known_tests [CompactSpace D] {d : D → G} {u : D → E} {R : D → D → Prop}
    (h : Known d u) {Q : E → E → Prop} (hq : ∀ x, Rule (u x) Q)
    (he : ∀ x y, Q (u x) (u y) → R x y) :
    ∃ κ : Type, ∃ W : Triangulation D κ, ∀ {x y}, Shared W x y → R x y := by
  obtain ⟨_,B,i,j,k,p,a,b,hp,_,hb,_,hu⟩ := h
  have hr (x) : Rule (p x) (fun y z => Q (b y) (b z)) :=
    Rule.comp (hb x) (by rw [hu]; exact hq x)
  exact hp.cells hr (fun x y h' => he x y (by rwa [hu,hu] at h'))

variable {A B M : Set X} {ι τ : Type} {T : Triangulation A ι} {U : Triangulation B τ}
    {V : Triangulation A (Finset ι)} {W : Triangulation B (Finset τ)}

theorem common_weights [CompactSpace M] [FiniteDimensional ℝ G] {d : M → G}
    {f : X → E} {g : X → F} (ha : M ⊆ A) (hb : M ⊆ B)
    (ht : Tracked T (f ∘ Subtype.val)) (hu : Tracked U (g ∘ Subtype.val))
    (hf : Known d (f ∘ Subtype.val)) (hg : Known d (g ∘ Subtype.val))
    (hv : Nested.Subdivides T V) (hw : Nested.Subdivides U W) :
    ∃ κ : Type, ∃ R : Triangulation M κ, (∀ s, OnFaces R (Trace M A V s)) ∧
      ∀ t, OnFaces R (Trace M B W t) := by
  let i := Set.inclusion ha
  let j := Set.inclusion hb
  have hi : Continuous i := (IsEmbedding.inclusion ha).continuous
  have hj : Continuous j := (IsEmbedding.inclusion hb).continuous
  obtain ⟨s,hs⟩ := core_of_image T hi
  obtain ⟨t,ht'⟩ := core_of_image U hj
  have hk := (ht.coords_known hi hf s).pair (hu.coords_known hj hg t)
  let Q (y z : (↥s → ℝ) × (↥t → ℝ)) := OrderTests y.1 z.1 ∧ OrderTests y.2 z.2
  have hr (x : (↥s → ℝ) × (↥t → ℝ)) : Rule x Q :=
    (Rule.comp (P := OrderTests) ((ContinuousLinearMap.fst ℝ (↥s → ℝ) (↥t → ℝ)).analyticAt x)
      (order_tests s _)).and
    (Rule.comp (P := OrderTests) ((ContinuousLinearMap.snd ℝ (↥s → ℝ) (↥t → ℝ)).analyticAt x)
      (order_tests t _))
  obtain ⟨κ,R,hR⟩ := known_tests (R := fun x y => Shared V (i x) (i y) ∧ Shared W (j x) (j y))
    hk (fun _ => hr _) (fun x y e =>
      ⟨(OrderTests.lift (x := ⟨i x,hs x⟩) (y := ⟨i y,hs y⟩) e.1).subdivision hv,
       (OrderTests.lift (x := ⟨j x,ht' x⟩) (y := ⟨j y,ht' y⟩) e.2).subdivision hw⟩)
  exact ⟨κ,R,trace_shared ha (fun e => (hR e).1),trace_shared hb (fun e => (hR e).2)⟩

variable {C : X → Chart X} {n : ℕ}

theorem recovered_common [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : X → E} {g : X → F} (ha : M ⊆ A) (hb : M ⊆ B)
    (hc : RealAtlas C n) (hm : IsCompact M) (hs : Semianalytic C M)
    (hf : Continuous f) (hg : Continuous g)
    (hr : ∀ x ∈ A, Recovered C f x) (hr' : ∀ x ∈ B, Recovered C g x)
    (ht : Tracked T (f ∘ Subtype.val)) (hu : Tracked U (g ∘ Subtype.val))
    (hv : Nested.Subdivides T V) (hw : Nested.Subdivides U W) :
    ∃ κ : Type, ∃ R : Triangulation M κ, (∀ s, OnFaces R (Trace M A V s)) ∧
      ∀ t, OnFaces R (Trace M B W t) := by
  let _ := isCompact_iff_compactSpace.mp hm
  have he := recovered_presentation hc hm hs (hf.prodMk hg)
    (fun x hx => (hr x (ha hx)).pair (hr' x (hb hx)) (hc.2.1 x))
  exact common_weights ha hb ht hu he.known.fst he.known.snd hv hw

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
