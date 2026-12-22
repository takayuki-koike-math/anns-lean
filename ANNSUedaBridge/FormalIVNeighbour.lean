module

public import ANNSUedaBridge.FormalIVNear

/-! # ANNS IV.2.14. Equality on a smaller neighbourhood and two-set gluing -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry
open Coherence QuotientCoherence

namespace Near
variable {R : LocRingSpC} {K L M : Set R.space} {U V W : Opens R.space} {x : R.space}

/-- Equality in a stalk persists for all nearby germs of the same pair. -/
theorem near_eq {s : Ringed.Sections R.space U} {t : Ringed.Sections R.space V}
    (hx : x ∈ U) (hy : x ∈ V) (e : germAt R hx s = germAt R hy t) :
    ∀ᶠ y in 𝓝 x, ∀ (hu : y ∈ U) (hv : y ∈ V), germAt R hu s = germAt R hv t := by
  obtain ⟨W,hw,i,j,eq⟩ := R.space.presheaf.germ_eq x hx hy s t e
  filter_upwards [W.isOpen.mem_nhds hw] with y hg
  intro ha hb
  exact (germAt_res i.le hg s).symm.trans
    ((congrArg (germAt R hg) eq).trans (germAt_res j.le hg t))

theorem neighbourhood {p : ∀ y : R.space, y ∈ U → Prop}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, p y hy) (i : K ⊆ (U : Set R.space)) :
    ∃ (V : Opens R.space) (j : V ≤ U), K ⊆ (V : Set R.space) ∧
      ∀ y (hy : y ∈ V), p y (j hy) := by
  let A : Set R.space := {y | ∀ hy : y ∈ U, p y hy}
  let V := U ⊓ (⟨interior A,isOpen_interior⟩ : Opens R.space)
  exact ⟨V,inf_le_left,fun y hy => ⟨i hy,mem_interior_iff_mem_nhds.mpr (h y hy)⟩,
    fun _ hy => (show _ ∈ A from interior_subset hy.2) hy.1⟩

theorem agree {s : Ringed.Sections R.space U} {t : Ringed.Sections R.space V}
    (i : K ⊆ (U : Set R.space)) (j : K ⊆ (V : Set R.space))
    (e : ∀ x (hx : x ∈ K), germAt R (i hx) s = germAt R (j hx) t) :
    ∃ D : Opens R.space, K ⊆ (D : Set R.space) ∧
      ∀ y ∈ D, ∀ (hu : y ∈ U) (hv : y ∈ V), germAt R hu s = germAt R hv t := by
  let A : Set R.space := {y | ∀ (hu : y ∈ U) (hv : y ∈ V), germAt R hu s = germAt R hv t}
  refine ⟨⟨interior A,isOpen_interior⟩,fun y hy => ?_,fun _ hy => interior_subset hy⟩
  exact mem_interior_iff_mem_nhds.mpr (near_eq (i hy) (j hy) (e y hy))

theorem shrink_eq (i : K ⊆ (U : Set R.space)) (s t : Ringed.Sections R.space U)
    (e : ofOpen i s = ofOpen i t) :
    ∃ (W : Opens R.space) (j : W ≤ U), K ⊆ (W : Set R.space) ∧
      R.space.presheaf.map (homOfLE j).op s = R.space.presheaf.map (homOfLE j).op t := by
  obtain ⟨D,q,r⟩ := agree (s := s) (t := t) i i (fun _ hx => congrArg (ev hx) e)
  refine ⟨D ⊓ U,inf_le_right,fun _ hx => ⟨q hx,i hx⟩,?_⟩
  apply TopCat.Presheaf.section_ext R.space.sheaf (D ⊓ U)
  intro y hy
  exact (germAt_res inf_le_right hy s).trans
    ((r y hy.1 hy.2 hy.2).trans (germAt_res inf_le_right hy t).symm)

theorem glue_pair (s : Ringed.Sections R.space U) (t : Ringed.Sections R.space V)
    (h : ∀ y (hu : y ∈ U) (hv : y ∈ V), germAt R hu s = germAt R hv t) :
    ∃ b : Ringed.Sections R.space (U ⊔ V),
      (∀ y (hy : y ∈ U), germAt R (U := U ⊔ V) (Or.inl hy) b = germAt R hy s) ∧
      (∀ y (hy : y ∈ V), germAt R (U := U ⊔ V) (Or.inr hy) b = germAt R hy t) := by
  let F : Bool → Opens R.space := fun i => if i then U else V
  let f : ∀ i, Ringed.Sections R.space (F i) := fun i => by
    cases i
    · exact t
    · exact s
  have u : ∀ i, F i ≤ U ⊔ V := by
    intro i
    cases i
    · exact le_sup_right
    · exact le_sup_left
  have q : U ⊔ V ≤ iSup F := by
    rintro y (hy|hy)
    · exact Opens.mem_iSup.mpr ⟨true,hy⟩
    · exact Opens.mem_iSup.mpr ⟨false,hy⟩
  have c : TopCat.Presheaf.IsCompatible R.space.presheaf F f := by
    intro i j
    apply TopCat.Presheaf.section_ext R.space.sheaf (F i ⊓ F j)
    intro y hy
    refine (germAt_res inf_le_left hy (f i)).trans
      (Eq.trans ?_ (germAt_res inf_le_right hy (f j)).symm)
    cases i <;> cases j
    · rfl
    · exact (h _ hy.2 hy.1).symm
    · exact h _ hy.1 hy.2
    · rfl
  obtain ⟨b,hb,_⟩ := R.space.sheaf.existsUnique_gluing' F (U ⊔ V)
    (fun i => homOfLE (u i)) q f c
  have l (i : Bool) (y) (hy : y ∈ F i) : germAt R (u i hy) b = germAt R hy (f i) :=
    (germAt_res (u i) hy b).symm.trans (congrArg (germAt R hy) (hb i))
  exact ⟨b,l true,l false⟩

end Near

end ANNS.ChapterIV.SteinLimit
