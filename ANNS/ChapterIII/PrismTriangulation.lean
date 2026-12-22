module

public import ANNS.ChapterIII.PrismPanels
public import ANNS.ChapterIII.PrismUniqueness
public import ANNS.ChapterIII.LocallyFinitePanels

/-! # A locally finite simplicial triangulation of any finite product -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.Prism

variable {J : Type} {ι : J → Type} [∀ j, LinearOrder (ι j)]
    {s t : Finset (∀ j, ι j)} {w z : (∀ j, ι j) → ℝ}

open CWBridge

variable {X : J → Type} [∀ j, TopologicalSpace (X j)] (T : ∀ j, Triangulation (X j) (ι j))


theorem same_weights (p q : simplices T)
    (x : closedFace p.val) (y : closedFace q.val) (he : x.val = y.val) :
    project T p x = project T q y := by
  have hm : marginal p.val x.val = marginal q.val y.val := by
    rw [marginal_subset (t := p.val ∪ q.val) Finset.subset_union_left x.property.2.1,
      marginal_subset (t := p.val ∪ q.val) Finset.subset_union_right y.property.2.1,he]
  funext j
  apply (T j).homeomorph.injective
  apply Subtype.ext
  rw [projection,projection]
  exact congrFun hm j

def Fits (U : Triangulation (∀ j, X j) (∀ j, ι j)) : Prop :=
  ∀ (x : ∀ j, X j) (s : Finset (∀ j, ι j)), Carried (U.homeomorph x).val s →
    Sorted s ∧ ∀ j, ((T j).homeomorph (x j)).val = marginal s (U.homeomorph x).val j

variable [Fintype J] [Nonempty J] [∀ j, T2Space (X j)]

theorem triangulation :
    ∃ U : Triangulation (∀ j, X j) (∀ j, ι j), Fits T U := by
  let D : simplices T → Type := fun p => ↥(closedFace p.val)
  let _ : ∀ p, CompactSpace (D p) :=
    fun p => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace p.val)
  have h (p q : simplices T) (x : D p) (y : D q) :
      project T p x = project T q y ↔ x.val = y.val := by
    refine ⟨fun he => unique p.property.2.1 q.property.2.1 x.property y.property ?_,
      same_weights T p q x y⟩
    funext j
    rw [← projection T p x j,← projection T q y j,he]
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := D) (fun p => p.val)
    (fun _ => Subtype.val) (fun _ => continuous_subtypeVal) (fun _ => Subtype.range_coe)
    (project T) (continuous_project T) (locally_finite_project T) (covers T) h
  refine ⟨U,?_⟩
  intro x s hs
  obtain ⟨p,z,rfl⟩ := covers T x
  rw [hu] at hs ⊢
  have hsub := hs.mono z.property
  refine ⟨fun v hv u hu => p.property.2.1 v (hsub hv) u (hsub hu),?_⟩
  intro j
  rw [projection,marginal_subset hsub hs.1.2.1]

end ANNS.ChapterIII.Triangulations.Prism
