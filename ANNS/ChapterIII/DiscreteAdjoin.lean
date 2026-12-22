module

public import ANNS.ChapterIII.RiemannSubordinate
public import ANNS.ChapterIII.FiniteComplement

/-! # Adjoining a closed discrete collection of isolated points -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open OpenCurve CWBridge FaceDisk Adjoin PanelGluing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

theorem discrete_adjoin (T : Triangulation X ι) {f : X → Y}
    (hp : IsProperMap f) (hf : Injective f) (hd : Sparse (range f)ᶜ)
    {V : Y → Set Y} (hv : ∀ y, V y ∈ 𝓝 y)
    (hs : ∀ s : T.complex.faces, ∃ y, f '' patch T s.val ⊆ V y) :
    ∃ κ : Type, ∃ U : Triangulation Y κ, Subordinate U V := by
  let I := ↥((range f)ᶜ : Set Y)
  let := compact_source T f
  have hc : ∀ j, Continuous (weight T f j) := by
    rintro (s|i)
    · exact continuous_subtypeVal.comp (relabel (eqLeft s.val _)).continuous
    exact continuous_const
  have hc' : ∀ j, Continuous (point T f j) := by
    rintro (s|i)
    · exact hp.continuous.comp (continuous_subtypeVal.comp (coords T s.property).symm.continuous)
    exact continuous_const
  have hcov (y : Y) : ∃ j z, point T f j z = y := by
    by_cases h : y ∈ range f
    · obtain ⟨x,rfl⟩ := h
      obtain ⟨s,h₁,h₂⟩ := (T.homeomorph x).property
      refine ⟨.inl ⟨s,h₁⟩,coords T h₁ ⟨x,h₂⟩,?_⟩
      exact congrArg (fun p => f p.val) ((coords T h₁).symm_apply_apply ⟨x,h₂⟩)
    exact ⟨.inr ⟨y,h⟩,(),rfl⟩
  let leftSets := fun s : T.complex.faces => f '' patch T s.val
  let rightSets := fun i : I => ({i.val} : Set Y)
  have hl : LocallyFinite leftSets :=
    proper_image (T.locallyFinite.preimage_continuous T.homeomorph.continuous) hp
  have hr : LocallyFinite rightSets := by
    intro y
    obtain ⟨K,hK,hy⟩ := exists_compact_mem_nhds y
    refine ⟨K,hy,((hd _ hK).preimage (f := fun i : I => i.val)
      Subtype.val_injective.injOn).subset ?_⟩
    rintro i ⟨x,hx,hx'⟩
    rw [show x = i.val from hx] at hx'
    exact ⟨i.property,hx'⟩
  have hsub (j : T.complex.faces ⊕ I) : range (point T f j) ⊆ Sum.elim leftSets rightSets j := by
    rcases j with s|i
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,((coords T s.property).symm x).property,rfl⟩
    rintro _ ⟨x,rfl⟩
    exact rfl
  obtain ⟨U,hu,he⟩ := assemble (D := source T f)
    (panels T f) (weight T f) hc (weight_range T f) (point T f) hc'
    ((finite_range_sum hl hr).subset hsub) hcov (same T f hf)
  refine ⟨_,U,?_⟩
  intro s
  have hm := (congrArg (fun K : PreAbstractSimplicialComplex (ι ⊕ I) => s.val ∈ K.faces) hu).mp s.property
  obtain ⟨p,hs'⟩ := hm.2
  have hv' : ∃ y, Sum.elim leftSets rightSets p ⊆ V y := by
    rcases p with p|p
    · exact hs p
    exact ⟨p.val,singleton_subset_iff.mpr (mem_of_mem_nhds (hv _))⟩
  obtain ⟨y,hy⟩ := hv'
  refine ⟨y,?_⟩
  intro x hx
  have h := closedFace_mono hs' hx
  rw [← weight_range] at h
  obtain ⟨a,ha⟩ := h
  exact hy (hsub p ⟨a,U.homeomorph.injective (Subtype.ext ((he p a).trans ha))⟩)

end ANNS.ChapterIII.Triangulations
