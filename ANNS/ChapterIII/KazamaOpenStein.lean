module

public import ANNS.ChapterIII.KazamaOpenSections
public import ANNS.ChapterIII.KazamaStein

/-! # ANNS III.2.203. Stein opens in the atlas of an open submanifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.OpenModel

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ComplexGeometry ComplexTangent ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry ANNS.ChapterIII.Coherence
open Suspension
variable {X : Type} [TopologicalSpace X] (L : Atlas X)
variable (U W : Opens X) {V : Opens X}

theorem asGlobal {R : LocRingSpC} {P : Opens R.space}
    (s : Sections (R.restrict P).space ⊤) :
    ∃ t : Sections R.space P, ∀ x : P,
      R.value x t = (R.restrict P).value (U:=⊤) ⟨x,trivial⟩ s := by
  let f := LocRingSpC.inclusion R P
  have : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion f.val :=
    AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.ofRestrict R.space P.isOpenEmbedding
  let Q := LocRingSpC.imageOpen f ⊤
  have i : P ≤ Q := fun x h => ⟨⟨x,h⟩,trivial,rfl⟩
  let g := LocRingSpC.extend f ⊤ s
  refine ⟨R.space.presheaf.map (homOfLE i).op g,fun x => ?_⟩
  exact (R.value_res i g x).trans (LocRingSpC.value_extend f ⊤ s ⟨x,trivial⟩)

def drop (x : inside U W) : W := ⟨x.val.val,x.property⟩

def unwrap (i : W ≤ U) : inside U W ≃ₜ W where
  toFun := drop U W
  invFun x := ⟨⟨x.val,i x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

abbrev view := (L.openAtlas U).object.restrict (inside U W)

theorem globals (s : Sections (L.object.restrict W).space ⊤) :
    ∃ t : Sections (view L U W).space ⊤, ∀ x : inside U W,
      (view L U W).value (U:=⊤) ⟨x,trivial⟩ t =
        (L.object.restrict W).value (U:=⊤) ⟨drop U W x,trivial⟩ s := by
  obtain ⟨f,hf⟩ := asGlobal (R:=L.object) (P:=W) s
  obtain ⟨b,hb⟩ := globalize (R:=(L.openAtlas U).object) (W:=inside U W) (lower L U W f)
  refine ⟨b,fun x => ?_⟩
  exact (hb x).trans ((Atlas.value (lower L U W f) x).trans ((lower_val L U W f x).trans
    ((Atlas.value (A:=L) f (drop U W x)).symm.trans (hf _))))

theorem stein_view [T2Space X] [SecondCountableTopology X] (i : W ≤ U) (s : SteinSpace (L.object.restrict W)) :
    SteinSpace (view L U W) := by
  let e := unwrap U W i
  constructor
  · intro K hK
    have h := (s.1 (e '' K) (hK.image e.continuous)).image e.symm.continuous
    have c := Contraction.open_complex (example_2_31_i (L.openAtlas U).manifold) (inside U W)
    refine h.of_isClosed_subset (hull_isClosed c K) ?_
    intro x hx
    refine ⟨e x,?_,e.symm_apply_apply x⟩
    intro b r p
    obtain ⟨t,ht⟩ := globals L U W b
    rw [show e x = drop U W x from rfl,← ht]
    exact hx t r fun y hy => by rw [ht];exact p (e y) (mem_image_of_mem _ hy)
  intro x y h
  obtain ⟨b,hb⟩ := s.2 (e x) (e y) (e.injective.ne h)
  obtain ⟨t,ht⟩ := globals L U W b
  exact ⟨t,fun a => hb ((ht x).symm.trans (a.trans (ht y)))⟩

end ANNS.ChapterIII.Kazama.OpenModel
