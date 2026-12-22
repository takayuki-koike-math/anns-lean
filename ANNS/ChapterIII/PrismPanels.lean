module

public import ANNS.ChapterIII.PrismExistence
public import ANNS.ChapterIII.FaceCell

/-! # Product simplices and the projection map to the product space -/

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


def simplices : Set (Finset (∀ j, ι j)) :=
  {s | s.Nonempty ∧ Sorted s ∧ ∀ j, projected s j ∈ (T j).complex.faces}

def project (p : simplices T) (x : closedFace p.val) (j : J) : X j :=
  (T j).homeomorph.symm ⟨_,projected p.val j,p.property.2.2 j,marginal_face x.property j⟩

theorem projection (p : simplices T) (x : closedFace p.val) (j : J) :
    ((T j).homeomorph (project T p x j)).val = marginal p.val x.val j := by
  unfold project
  rw [Homeomorph.apply_symm_apply]

theorem in_factor (p : simplices T) (x : closedFace p.val) (j : J) :
    project T p x j ∈ patch (T j) (projected p.val j) := by
  change ((T j).homeomorph (project T p x j)).val ∈ closedFace (projected p.val j)
  rw [projection]
  exact marginal_face x.property j

theorem continuous_project (p : simplices T) : Continuous (project T p) := by
  apply continuous_pi
  intro j
  exact (T j).homeomorph.symm.continuous.comp
    (((marginal_continuous p.val j).comp continuous_subtypeVal).subtype_mk _)

omit [∀ j, LinearOrder (ι j)] in
theorem finite_labels (F : ∀ j, Set (T j).complex.faces) (hf : ∀ j, (F j).Finite)
    (j : J) : (⋃ p ∈ F j, (p.val : Set (ι j))).Finite :=
  (hf j).biUnion (fun _ _ => Finset.finite_toSet _)

variable [Fintype J]

theorem locally_finite_project : LocallyFinite (fun p => range (project T p)) := by
  intro y
  choose V hv hf using fun j =>
    ((T j).locallyFinite.preimage_continuous (T j).homeomorph.continuous) (y j)
  let F (j : J) := {s : (T j).complex.faces | (patch (T j) s.val ∩ V j).Nonempty}
  let L (j : J) := ⋃ s ∈ F j, (s.val : Set (ι j))
  let U := {x : ∀ j, X j | ∀ j, x j ∈ V j}
  have hu : U ∈ 𝓝 y := by
    change ∀ᶠ x in 𝓝 y, ∀ j, x j ∈ V j
    exact Filter.eventually_all.mpr fun j => (continuous_apply j).continuousAt (hv j)
  have hL : {u : ∀ j, ι j | ∀ j, u j ∈ L j}.Finite :=
    Set.Finite.pi' (finite_labels T F hf)
  refine ⟨U,hu,(hL.toFinset.powerset.finite_toSet.preimage
    (f := fun p : simplices T => p.val) Subtype.val_injective.injOn).subset ?_⟩
  rintro p ⟨_,⟨x,rfl⟩,hx⟩
  apply Finset.mem_powerset.mpr
  intro v hv
  apply hL.mem_toFinset.mpr
  intro j
  let a : (T j).complex.faces := ⟨projected p.val j,p.property.2.2 j⟩
  have ha : a ∈ F j := ⟨_,in_factor T p x j,hx j⟩
  exact mem_iUnion₂.mpr ⟨a,ha,Finset.mem_image_of_mem _ hv⟩

variable [Nonempty J]

theorem covers (x : ∀ j, X j) : ∃ p z, project T p z = x := by
  let y (j : J) := ((T j).homeomorph (x j)).val
  choose B hB hb using fun j => exists_face ((T j).homeomorph (x j)).property
  obtain ⟨s,w,hc,hs,hw,he⟩ := exists_chain (x := y) hb
  have hn : s.Nonempty := by
    obtain rfl|h := s.eq_empty_or_nonempty
    · simpa using hw.2.2
    exact h
  have hm (j : J) : projected s j ∈ (T j).complex.faces :=
    ((T j).complex.isRelLowerSet_faces (hB j)).2 (hs j) (hn.image _)
  let p : simplices T := ⟨s,hn,hc,hm⟩
  refine ⟨p,⟨w,hw⟩,?_⟩
  funext j
  apply (T j).homeomorph.injective
  apply Subtype.ext
  rw [projection]
  exact congrFun he j

end ANNS.ChapterIII.Triangulations.Prism
