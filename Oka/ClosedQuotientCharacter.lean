module

public import Oka.ClosedQuotientStalk
public import Oka.AnalyticStalkLocal

/-! Complex evaluation on the quotient value rings and the distinction between vanishing of a function and vanishing of its germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (l : ∀ p : E, F p.val ≤ maximal D p.val)

def character (p : E) : Residue D F p.val →+* ℂ :=
  let _ := StalkRing.ring D p.val
  Ideal.Quotient.lift (F p.val) (StalkRing.eval D p.val) (fun _ ha => l p ha)

theorem character_mk (p : E) (x : stalk S p.val) :
    character D F l p (mk D F p.val x) = StalkRing.eval D p.val x := rfl

theorem character_value (hp : p.val ∈ U) (x : Coeff S U) :
    character D F l p (value D F hp x) = B.ev ⟨p.val,hp⟩ (D.map U x) :=
  StalkRing.eval_germ D hp x

theorem character_surjective (b : Atlas B) (p : E) :
    Function.Surjective (character D F l p) := by
  intro z
  obtain ⟨x,h⟩ := StalkRing.eval_surjective D b p.val z
  exact ⟨mk D F p.val x,h⟩

theorem residue_unit (b : Atlas B) (p : E) (s : Residue D F p.val) :
    IsUnit s ↔ character D F l p s ≠ 0 := by
  refine ⟨fun h => (h.map _).ne_zero,?_⟩
  obtain ⟨x,rfl⟩ := mk_surjective D F p.val s
  intro h
  exact ((StalkRing.unit_iff D b x).mpr h).map (mk D F p.val)

theorem germ_unit (h : OpenMembership F) (b : Atlas B) (hp : p ∈ P)
    (a : Coeff (sheaf D F E) P) :
    IsUnit (germ (sheaf D F E) hp a) ↔
      character D F l p (eval D F (⟨p,hp⟩ : P) a) ≠ 0 := by
  rw [← stalkEquiv_germ D F h,← residue_unit D F l b]
  refine ⟨fun t => t.map _,fun t => ?_⟩
  simpa only [RingEquiv.symm_apply_apply] using t.map (stalkEquiv D F h p).symm
end Oka.Grauert.ClosedQuotient
