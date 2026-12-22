module

public import ANNSUedaBridge.PairShrink

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Realizing compatible representatives on one common neighborhood of a compact set -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] {C : Set X}
open scoped Classical
namespace GlobalSections

theorem glue [T2Space X] (hc : IsCompact C) (U : C → Opens X) (hu : ∀ p : C,p.val ∈ U p)
    (f : C → X → ℂ)
    (h : ∀ i j (p : C),p.val ∈ U i → p.val ∈ U j → f i =ᶠ[𝓝 p.val] f j) :
    ∃ (D : Opens X) (_ : C ⊆ D) (g : X → ℂ),∀ x ∈ D,
      ∃ i : C,x ∈ U i ∧ g =ᶠ[𝓝 x] f i := by
  have c : C ⊆ ⋃ i,(U i : Set X) := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩
  obtain ⟨S,e⟩ := hc.elim_finite_subcover _ (fun i => (U i).isOpen) c
  have d (x : X) (hx : x ∈ C) : ∃ i : S,x ∈ U i.val := by
    obtain ⟨i,t⟩ := mem_iUnion.mp (e hx)
    obtain ⟨a,v⟩ := mem_iUnion.mp t
    exact ⟨⟨i,a⟩,v⟩
  obtain ⟨W,hw,sub,agree⟩ := shrink_pairs hc (fun i : S => U i.val) d
    (fun i j x => f i.val x = f j.val x) (fun i j x hx => h i.val j.val ⟨x,hx⟩)
  let D := iSup W
  let g := fun x : X => if H : ∃ i : S,x ∈ W i then f H.choose.val x else 0
  refine ⟨D,fun x hx => Opens.mem_iSup.mpr (hw x hx),g,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  refine ⟨i.val,sub i hi,?_⟩
  filter_upwards [(W i).isOpen.mem_nhds hi] with y hy
  have b : ∃ j : S,y ∈ W j := ⟨i,hy⟩
  exact (dite_eq_left b).trans (agree b.choose i y b.choose_spec hy)

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
