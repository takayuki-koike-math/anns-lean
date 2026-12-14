module

public import ANNS.ChapterI.SectionShrinking

/-! # I.8.4. Shrinking locally invertible restrictions with an ambient regularity condition -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.NormalTube

variable {V C : Type*} [TopologicalSpace V] [TopologicalSpace C]
    {S : Set V}

def LocalInverse (F : S → C) (P : (C → V) → C → Prop) (z : S) : Prop :=
  ∃ g : C → V, (∀ᶠ w in 𝓝 z, g (F w)=w.val) ∧
    ∀ᶠ y in 𝓝 (F z), ContinuousAt g y ∧ P g y ∧ ∃ w : S, g y=w.val ∧ F w=y

variable {F : S → C} {P : (C → V) → C → Prop} {z : S}

theorem LocalInverse.eventually (h : LocalInverse F P z) (hc : ContinuousAt F z) :
    ∀ᶠ w in 𝓝 z, LocalInverse F P w := by
  obtain ⟨g,h₁,h₂⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr h₁,
    hc.eventually (eventually_eventually_nhds.mpr h₂)] with w hw hw'
  exact ⟨g,hw,hw'⟩

theorem LocalInverse.injective (h : LocalInverse F P z) :
    ∃ W ∈ 𝓝 z, InjOn F W := by
  obtain ⟨g,h₁,_⟩ := h
  exact ⟨_,h₁,fun _ h₁ _ h₂ he ↦ Subtype.ext (h₁.symm.trans ((congrArg g he).trans h₂))⟩

theorem LocalInverse.local_image (h : LocalInverse F P z) {U : Set S} (hu : U ∈ 𝓝 z) :
    ∃ g : C → V,P g (F z) ∧ ∀ᶠ y in 𝓝 (F z),∃ w ∈ U, g y=w.val ∧ F w=y := by
  obtain ⟨g,h₁,h₂⟩ := h
  refine ⟨g,h₂.self_of_nhds.2.1,?_⟩
  have ho := (show IsInducing (Subtype.val : S → V) from IsInducing.subtypeVal).nhds_eq_comap z
  rw [ho] at hu
  obtain ⟨A,ha,hU⟩ := Filter.mem_comap.mp hu
  have hz : A ∈ 𝓝 (g (F z)) := by rwa [h₁.self_of_nhds]
  filter_upwards [h₂,h₂.self_of_nhds.1.preimage_mem_nhds hz] with y hy hA
  obtain ⟨w,he,hw⟩ := hy.2.2
  exact ⟨w,hU (show w.val ∈ A from he ▸ (show g y ∈ A from hA)),he,hw⟩

theorem open_range {U : Set S} (ho : IsOpen U) (h : ∀ z ∈ U,LocalInverse F P z) :
    IsOpen (F '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨g,_,he⟩ := (h z hz).local_image (ho.mem_nhds hz)
  exact he.mono fun _ ⟨w,hw,_,hw'⟩ ↦ ⟨w,hw,hw'⟩

theorem shrink_inverse {B : Type*} [TopologicalSpace B] [MetrizableSpace V] [MetrizableSpace C]
    {π : S → B} {σ : B → S} {i : B → C}
    (hπ : Continuous π) (hσ : Continuous σ) (hπσ : ∀ b,π (σ b)=b)
    (hi : IsEmbedding i) (he : ∀ b,F (σ b)=i b) {U : Set S} (hu : IsOpen U)
    (hc : ContinuousOn F U) (huσ : ∀ b,σ b ∈ U) (hl : ∀ b,LocalInverse F P (σ b)) :
    ∃ N : Set S,IsOpen N ∧ N ⊆ U ∧ (∀ b, σ b ∈ N) ∧ InjOn F N ∧ IsOpen (F '' N) ∧
      ∀ z ∈ N,LocalInverse F P z := by
  let A := U ∩ {z | LocalInverse F P z}
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hz'⟩
    have hh := hu.mem_nhds hz
    exact inter_mem hh (LocalInverse.eventually hz' (hc.continuousAt hh))
  have hw : ∀ b,∃ W ∈ 𝓝 (σ b), W ⊆ A ∧ InjOn F W := by
    intro b
    obtain ⟨W,hW,hin⟩ := (hl b).injective
    exact ⟨W ∩ A,inter_mem hW (ha.mem_nhds ⟨huσ b,hl b⟩),inter_subset_right,hin.mono inter_subset_left⟩
  obtain ⟨N,hn,hna,hz,hf⟩ := shrink_embedded hπ hσ hπσ hi he ha (hc.mono inter_subset_left) hw
  have hlocal : ∀ z ∈ N,LocalInverse F P z := fun _ h ↦ (hna h).2
  exact ⟨N,hn,hna.trans inter_subset_left,hz,hf,open_range hn hlocal,hlocal⟩

end ANNS.NormalTube
