module

public import ANNS.ChapterI.RotateLift

/-! # The concrete gluing relation on ℝ × ℂ and the classified bundle
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.AlgebraicTopology.CircleSuspension

open ANNS.CousinData ANNS.CousinData.Flat

abbrev Line (θ : ℝ) := (datum θ).TotalSpace (F := ℂ)
abbrev Discrete (θ : ℝ) :=
  (datum θ).DiscreteTotalSpace (F := ℂ) (frames.flat (rotation θ))

def glue (θ : ℝ) (p : ℝ × ℂ) : Line θ := frames.associate (rotation θ) (lift p.1,p.2)

theorem glue_quotient (θ : ℝ) : IsQuotientMap (glue θ) :=
  (frames.associate_quotient (F := ℂ) (rotation θ)).comp
    (realModel.prodCongr (Homeomorph.refl ℂ)).isQuotientMap

theorem glue_eq (θ : ℝ) (p q : ℝ × ℂ) :
    glue θ p = glue θ q ↔ relation θ p q := by
  rw [eq_comm,glue,glue,frames.associate_eq_iff]
  constructor
  · rintro ⟨g,hg,hz⟩
    change lift q.1 = frames.deck g (lift p.1) at hg
    rw [lift_deck] at hg
    exact ⟨winding g,lift_injective hg,hz⟩
  · rintro ⟨m,h,hz⟩
    obtain ⟨g,rfl⟩ := winding_bijective.2 m
    refine ⟨g,?_,hz⟩
    change lift q.1 = frames.deck g (lift p.1)
    rw [lift_deck,h]

def glued (θ : ℝ) : TotalSpace θ ≃ₜ Line θ :=
  (Homeomorph.Quotient.congrRight (fun a b ↦ (glue_eq θ a b).symm)).trans
    (IsQuotientMap.homeomorph (f := (⟨glue θ,(glue_quotient θ).continuous⟩ : C(ℝ × ℂ,Line θ)))
      (glue_quotient θ))

theorem glued_mk (θ : ℝ) (p : ℝ × ℂ) :
    glued θ (Quotient.mk (gluingSetoid θ) p) = glue θ p := rfl

theorem glued_over (θ : ℝ) (p : ℝ × ℂ) :
    (datum θ).projection (glued θ (Quotient.mk (gluingSetoid θ) p)) = circleCover p.1 :=
  lift_proj p.1

def coords (θ : ℝ) : Line θ ≃ₜ Circle × ℂ :=
  (glued θ).symm.trans (trivialization θ)

theorem coords_glue (θ : ℝ) (p : ℝ × ℂ) :
    coords θ (glue θ p) = (circleCover p.1,weight θ p.1*p.2) := by
  rw [← glued_mk,coords,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,trivialization_mk]

def dRotation (θ : ℝ) : Rep (1 : Circle) (DiscreteCopy Circle) :=
  (discreteGroupEquiv Circle).symm.toMonoidHom.comp (rotation θ)

def dglue (θ : ℝ) (p : ℝ × DiscreteCopy ℂ) : Discrete θ :=
  frames.associate (dRotation θ) (lift p.1,p.2)

theorem dglue_quotient (θ : ℝ) : IsQuotientMap (dglue θ) :=
  (frames.associate_quotient (F := DiscreteCopy ℂ) (dRotation θ)).comp
    (realModel.prodCongr (Homeomorph.refl (DiscreteCopy ℂ))).isQuotientMap

abbrev proj (θ : ℝ) : Discrete θ → Circle :=
  ((datum θ).discrete (frames.flat _)).projection

theorem covering (θ : ℝ) : IsCoveringMap (proj θ) :=
  ((datum θ).discrete (frames.flat _)).isCoveringMap_projection

def curve (θ : ℝ) (z : ℂ) (s : ℝ) : Discrete θ :=
  dglue θ (s,WithTopology.toTopology ⊥ z)

theorem curve_over (θ : ℝ) (z : ℂ) : proj θ ∘ curve θ z = circleCover := funext lift_proj

theorem curve_eq (θ : ℝ) (z w : ℂ) (s t : ℝ) :
    curve θ z s = curve θ w t ↔ relation θ (s,z) (t,w) := by
  let e : Discrete θ ≃ Line θ := {
    toFun a := ⟨a.1,(show DiscreteCopy ℂ from a.2).ofTopology⟩
    invFun a := ⟨a.1,WithTopology.toTopology ⊥ a.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← e.injective.eq_iff,← glue_eq]
  rfl

end ANNS.AlgebraicTopology.CircleSuspension
