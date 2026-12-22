module

public import ANNS.ChapterIII.FaceStructure
public import ANNS.ChapterIII.StellarMark
public import ANNS.ChapterIII.CompatibleFamily

/-! # Simultaneous triangulation of closed subsets with finite frontiers

A cell which meets the frontier is one of the new vertices. Every other
open cell is connected and lies on just one side of the frontier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

open CWBridge

variable {S : Set X} {m : ℕ}

theorem cell_dichotomy {C : Set X} (hc : IsPreconnected C)
    (hs : IsClosed S) (hf : ∀ z ∈ C ∩ frontier S, ∀ y ∈ C, y = z) :
    C ⊆ S ∨ Disjoint C S := by
  by_cases h : (C ∩ frontier S).Nonempty
  · obtain ⟨z,hz⟩ := h
    exact Or.inl (fun y hy => (hf _ hz _ hy).symm ▸ hs.frontier_subset hz.2)
  have he (x : X) (hx : x ∈ C) (hx' : x ∈ S) : x ∈ interior S :=
    by_contra fun hn => h ⟨x,hx,subset_closure hx',hn⟩
  by_cases hd : Disjoint C S
  · exact Or.inr hd
  obtain ⟨x,hx,hxs⟩ := not_disjoint_iff.mp hd
  left
  intro y hy
  by_contra hn
  obtain ⟨z,_,hi,hz⟩ := hc (interior S) Sᶜ isOpen_interior hs.isOpen_compl
    (fun p hp => or_iff_not_imp_right.mpr fun hq => he p hp (not_not.mp hq))
    ⟨x,hx,he x hx hxs⟩ ⟨y,hy,hn⟩
  exact hz (interior_subset hi)

theorem adapted_marked (T : Triangulation X ι) (hs : IsClosed S)
    (h : ∀ z ∈ frontier S, ∃ i : ι, (T.homeomorph z).val ∈ closedFace {i}) :
    letI := complex T
    Adapted S := by
  let := complex T
  intro i
  apply cell_dichotomy _ hs
  · rw [interior_eq T i]
    rintro z ⟨hz,hz'⟩ y hy
    obtain ⟨v,hv⟩ := h z hz'
    have e : i.2.val = {v} := Carried.unique hz (Carried.single hv)
    have hy' : (T.homeomorph y).val ∈ closedFace i.2.val := hy.1
    rw [e] at hy'
    exact T.homeomorph.injective (Subtype.ext (single_unique hy' hv))
  · change IsPreconnected ((cm T i.2).equiv '' Metric.ball 0 1)
    exact (convex_ball (0 : Fin i.1 → ℝ) 1).isPreconnected.image _
      ((cm T i.2).continuous.mono Metric.ball_subset_closedBall)

theorem adapted_family (h : Triangulable X) {A : Set X} {B : Fin m → Set X}
    (ha : IsClosed A) (hf : (frontier A).Finite)
    (hb : ∀ j, IsClosed (B j)) (hg : ∀ j, (frontier (B j)).Finite) :
    ∃ c : Topology.CWComplex (univ : Set X), letI := c
    Nonempty (Cells.Structure X) ∧ Adapted A ∧ ∀ j, Adapted (B j) := by
  obtain ⟨ι,T,hT⟩ := mark_points h (hf.union (Set.finite_iUnion hg))
  exact ⟨complex T,⟨structureOf T⟩,adapted_marked T ha (fun z hz => hT z (Or.inl hz)),
    fun j => adapted_marked T (hb j) (fun z hz => hT z (Or.inr (mem_iUnion.mpr ⟨j,hz⟩)))⟩

end ANNS.ChapterIII.Triangulations
