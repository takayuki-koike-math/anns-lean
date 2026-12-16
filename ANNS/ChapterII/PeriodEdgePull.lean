module

public import ANNS.ChapterII.PeriodEdgeUnion

/-! # ANNS II.3.81–84. Restriction to a second simplicial set on all intersections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.CechPeriod

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
variable {ι : Type} {X : SSet.{0}} (U : ι → X.Subcomplex)

variable {Y : SSet.{0}} (f : Y ⟶ X)


def family (i : ι) : Y.Subcomplex := (U i).preimage f

theorem union_family : union (family U f) = (union U).preimage f := by
  ext a s
  simp [family,union]

def part {q : ℕ} (t : Fin (q+1) → ι) :
    (intersection (family U f) t : SSet) ⟶ (intersection U t : SSet) where
  app a := TypeCat.ofHom (fun s ↦ ⟨f.app a s.val, by
    have h := s.property
    simp only [intersection,Subfunctor.iInf_obj,Set.mem_iInter] at h ⊢
    exact h⟩)
  naturality a b g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    have h := ConcreteCategory.congr_hom (f.naturality g) (show Y.obj a from s.val)
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
    exact h

def restriction (p q : ℕ) : Cochain U ℂ p q →ₗ[ℤ] Cochain (family U f) ℂ p q where
  toFun c t := Integral.SimplicialCochains.pullback ℂ (part U f t) p (c t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restriction_coboundary (p q : ℕ) (a : Cochain U ℂ p q) :
    restriction U f p (q+1) (coboundary U ℂ p q a) =
      coboundary (family U f) ℂ p q (restriction U f p q a) := by
  funext t s
  change coboundary U ℂ p q a t ((part U f t).app _ s) = _
  rw [coboundary_apply,coboundary_apply]
  simp only [Finset.sum_apply,Pi.smul_apply]
  rfl

theorem restriction_d (p q : ℕ) (a : Cochain U ℂ p q) :
    restriction U f (p+1) q (differential U ℂ p q a) =
      differential (family U f) ℂ p q (restriction U f p q a) := by
  funext t
  exact Integral.SimplicialCochains.pullback_differential ℂ (part U f t) p _

def restrictionHom : Hom (signedDiagram U ℂ) (signedDiagram (family U f) ℂ) where
  component p q := restriction U f q p
  horizontal p q := restriction_coboundary U f q p
  vertical p q c := by
    change restriction U f (q+1) p ((-1 : ℤ)^p • differential U ℂ q p c) =
      (-1 : ℤ)^p • differential (family U f) ℂ q p (restriction U f q p c)
    rw [map_smul,restriction_d]

theorem restriction_total (m : ℕ) (z : SC X m) :
    (restrictionHom U f).totalMap m
        (unionTotalEquiv U ℂ m (scClass _ m (pull (union U).ι m z))) =
      unionTotalEquiv (family U f) ℂ m
        (scClass _ m (pull (union (family U f)).ι m (pull f m z))) := by
  rw [union_class,union_class]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact (restrictionHom U f).ambient_single 0 m (augmentation U ℂ m (pull (union U).ι m z).val)

end ANNS.ChapterII.CechPeriod
