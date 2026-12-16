module

public import ANNS.ChapterII.TransitionClass

/-! # II.3.117. Discrete fibres detect locally constant changes of flat frames -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
variable {X : TopCat.{0}}

namespace FlatClass
namespace Extension
open scoped Classical
variable {G F : Type} [CommGroup G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [FaithfulSMul G F] [ContinuousSMul G F]
    (P Q : Presented X G F)

open Topology

/-- Reading the discrete image of a fixed vector in a chart gives a locally constant map. -/
theorem orbit_local (v : F) (f : P.space.Total ≃ₜ Q.space.Total)
    (D : Change P.space.atlas.cocycle Q.space.atlas.cocycle X)
    (h : P.space.atlas.ActsBy Q.space.atlas f D)
    (ht : Continuous (P.space.atlas.onDiscrete Q.space.atlas P.flat Q.flat f)) (a : X) :
    IsLocallyConstant (fun x : D.W a ↦ D.ψ a x • v) := by
  let c := P.space.atlas.cocycle.discrete P.flat
  let e := Q.space.atlas.cocycle.discrete Q.flat
  let L : D.W a → ↥(c.U (D.l a)) × DiscreteCopy F :=
    fun x ↦ (⟨x.val,D.left a x.property⟩,WithTopology.toTopology ⊥ v)
  let R : D.W a → ↥(e.U (D.r a)) × DiscreteCopy F :=
    fun x ↦ (⟨x.val,D.right a x.property⟩,WithTopology.toTopology ⊥ (D.ψ a x • v))
  have hl : Continuous L := (continuous_subtypeVal.subtype_mk _).prodMk continuous_const
  have hr : Continuous R := by
    have emb : IsOpenEmbedding (e.chartLift (F := DiscreteCopy F) (D.r a)) :=
      isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
        ⟨e.continuous_chartLift _,fun _ _ he ↦
          (e.chartHomeomorph _).symm.injective (Subtype.ext he),e.isOpenMap_chartLift _⟩
    apply emb.isInducing.continuous_iff.mpr
    exact (ht.comp ((c.continuous_chartLift (D.l a)).comp hl)).congr
      (fun x ↦ P.space.atlas.onDiscrete_lift Q.space.atlas P.flat Q.flat f D h a x x.property v)
  exact ((IsLocallyConstant.iff_continuous _).mpr hr.snd).comp WithTopology.ofTopology

theorem class_eq_of_orbit (v : F) (hv : Function.Injective (fun g : G ↦ g • v))
    (h : P.Isomorphic Q) : classOfBundle P = classOfBundle Q := by
  obtain ⟨f,_,⟨D,hd⟩,ht⟩ := h
  apply cech_eq_of_change P.flat Q.flat D (P.space.atlas.compatible_of_actsBy Q.space.atlas hd)
  intro a
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  exact ((orbit_local P Q v f D hd ht a).eventually_eq x).mono fun _ he ↦ hv he

variable [IsTopologicalGroup G]

theorem iso_of_class_eq (h : classOfBundle P = classOfBundle Q) : P.Isomorphic Q := by
  obtain ⟨D,hD,hl⟩ := change_of_cech_eq P.flat Q.flat h
  exact P.space.atlas.flatIsomorphic_of_change Q.space.atlas P.flat Q.flat D hD hl

end Extension
end FlatClass
end ANNS.ChapterII.Transition
