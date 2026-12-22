module

public import ANNS.ChapterIII.PshSpaceOn

/-! # ANNS III.2.87. Transporting arbitrary extension conditions through the homeomorphism of the reduction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Space

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent TopologicalSpace CategoryTheory
open Oka.Stein Oka.Grauert Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z} {x : X} {y : Y}
    {n m k : ℕ} {D : Type} {u : X → D} {U V : Opens X} {f : TopCat.of X ⟶ TopCat.of Y}

theorem reverse_chart {e : X ≃ₜ Y} (h : Oka.Grauert.Chart A B e) :
    Oka.Grauert.Chart B A e.symm where
  emb := e.symm.isOpenEmbedding
  pull := by
    intro U V hm s
    obtain ⟨W,t,hw,he⟩ := h.forward V s
    have i : U ≤ W := by
      intro y hy
      show y ∈ (W : Set Y)
      rw [hw]
      exact ⟨e.symm y,hm hy,e.apply_symm_apply _⟩
    refine ⟨Oka.Transfer.ρ B.R i t,fun y hy ↦ ?_⟩
    have ht : e (e.symm y) ∈ W := by rw [e.apply_symm_apply]; exact i y.prop
    rw [B.res]
    refine Eq.trans ?_ (he ⟨e.symm y,hy⟩ ht).symm
    exact congrArg (fun z : W ↦ B.ev z t) (Subtype.ext (e.apply_symm_apply y).symm)
  forward := by
    intro U s
    let V : Opens X := ⟨e ⁻¹' U,U.isOpen.preimage e.continuous⟩
    obtain ⟨t,he⟩ := h.pull (U := V) (V := U) (fun _ hx ↦ hx) s
    refine ⟨V,t,?_,fun y hy ↦ ?_⟩
    · ext z
      constructor
      · exact fun hz ↦ ⟨e z,hz,e.symm_apply_apply _⟩
      rintro ⟨w,hw,rfl⟩
      exact (show e (e.symm w) ∈ U from by rwa [e.apply_symm_apply])
    have ht : e (e.symm y) ∈ U := by rw [e.apply_symm_apply]; exact y.prop
    refine Eq.trans ?_ (he ⟨e.symm y,hy⟩ ht).symm
    exact congrArg (fun z : U ↦ B.ev z s) (Subtype.ext (e.apply_symm_apply y).symm)

theorem transport {P : Condition D} (e : X ≃ₜ Y) (a : Patch B (e x))
    (U : Opens X) (hx : x ∈ U) (j : U → a.base)
    (hj : Oka.Grauert.Chart (onOpen A U) (onOpen B a.base) j)
    (he : ∀ z : U, (j z).val = e z) {v : Y → D} (hv : InPatch a P v) :
    Extends A P (v ∘ e) x := by
  obtain ⟨S,g,ho,hm,hg,hv⟩ := hv
  have h : Presentation (onOpen A U) (fun p : U ↦ a.j (e p.val)) := by
    have hp := hj.presentation a.pres
    simpa only [Function.comp_def,he] using hp
  exact ⟨⟨U,hx,_,a.j ∘ e,h⟩,S,g,ho,hm,hg,hv.comp_tendsto (e.continuous.tendsto x)⟩

end ANNS.ChapterIII.Plurisubharmonic.Space
