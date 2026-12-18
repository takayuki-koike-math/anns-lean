module

public import ANNS.ChapterIII.EvenHolomorphicCover

/-! # ANNS III.2.42. Change of source by a biholomorphism preserves ramification and sheet count -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

variable {D : Set Y} {q : ℕ}

theorem LocalIso.comp (a : C.Biholo A) {z : Z} (h : LocalIso A B F (a.e z)) :
    LocalIso C B (F ∘ a.e) z := by
  obtain ⟨hf,g,hg,hl,hr⟩ := h
  refine ⟨hf.comp (a.hol z),a.e.symm ∘ g,(a.inv _).comp hg,?_,?_⟩
  · filter_upwards [(a.hol z).1.eventually hl] with u hu
    exact (congrArg a.e.symm hu).trans (a.e.symm_apply_apply u)
  filter_upwards [hr] with u hu
  exact (congrArg F (a.e.apply_symm_apply _)).trans hu

theorem localIso_comp_iff (a : C.Biholo A) {z : Z} :
    LocalIso C B (F ∘ a.e) z ↔ LocalIso A B F (a.e z) := by
  refine ⟨fun h ↦ ?_,LocalIso.comp a⟩
  have h' := LocalIso.comp a.symm (z := a.e z) (F := F ∘ a.e)
    (show LocalIso C B (F ∘ a.e) (a.e.symm (a.e z)) by rw [a.e.symm_apply_apply]; exact h)
  have he : (F ∘ a.e) ∘ a.symm.e = F := funext fun u ↦ congrArg F (a.e.apply_symm_apply u)
  rwa [he] at h'

theorem UnramifiedOn.comp (a : C.Biholo A) (h : UnramifiedOn A B F D) :
    UnramifiedOn C B (F ∘ a.e) D :=
  ⟨h.1,h.2.1.comp_homeomorph a.toHomeomorph,fun _ hz ↦ LocalIso.comp a (h.2.2 _ hz)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem Sheets.comp (a : Z ≃ X) (h : Sheets F D q) : Sheets (F ∘ a) D q := by
  intro y hy
  obtain ⟨hs,he⟩ := h y hy
  refine ⟨show (a ⁻¹' (F ⁻¹' {y})).Finite from hs.preimage a.injective.injOn,?_⟩
  change (a ⁻¹' (F ⁻¹' {y})).ncard = q
  rw [Set.ncard,Set.encard_preimage_of_bijective a.bijective]
  exact he

theorem Branched.comp (a : C.Biholo A) (h : Branched A B F D q) :
    Branched C B (F ∘ a.e) D q := by
  obtain ⟨hf,hp,hs,hd,hd',hy,hx,hu,hq⟩ := h
  obtain ⟨hpf,hff⟩ := (finite_morphism hf).mp hp
  exact ⟨hf.comp a.hol,(finite_morphism _).mpr
    ⟨hpf.comp a.toHomeomorph.isProperMap,fun y ↦ show (a.e ⁻¹' (F ⁻¹' {y})).Finite from
      (hff y).preimage a.e.injective.injOn⟩,
    hs.comp a.e.surjective,hd,hd',hy,hx.preimage a.toHomeomorph.isOpenMap,hu.comp a,hq.comp a.e⟩

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
