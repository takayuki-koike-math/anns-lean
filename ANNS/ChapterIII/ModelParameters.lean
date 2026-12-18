module

public import ANNS.ChapterIII.ScalarGerm
public import ANNS.ChapterIII.TaylorSeparation
public import Oka.CoordinateProjection

/-! # ANNS III.2.34. Centred coordinate functions in the actual stalk and in Oka's germ ring -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

open Oka.AnalyticSheaf
open scoped HolStalk

def coord (Ω : Opens (H n)) (i : Fin n) : (domain Ω).Ring ⊤ :=
  (domain Ω).ofGood ⊤ (fun x ↦ x.val i) (fun x _ ↦
    (domain_iff (u := fun z : H n ↦ z i) (fun _ ↦ rfl)).mpr
      (Oka.Grauert.Coordinate.analytic_coord i x.val))

theorem coord_value (x : Ω) (i : Fin n) : (model Ω).germValue x
    (globalGerm (model Ω) x (coord Ω i)) = x.val i :=
  Atlas.value (coord Ω i) ⟨x,trivial⟩

def parameter (x : Ω) (i : Fin n) : LocalRing (model Ω) x :=
  globalGerm (model Ω) x (coord Ω i) - scalar (model Ω) x (x.val i)

def center (x : Ω) : LocalRing (model Ω) x ≃+* Oka.HolGerm (H n) :=
  (domainStalk x).symm.trans (Holomorphic.stalkEquiv x)

theorem center_ofFun (x : Ω) (g : H n → ℂ) (hg : ∀ y, AnalyticAt ℂ g y)
    (s : (domain Ω).Ring ⊤) (he : ∀ y : (⊤ : Opens Ω), s.val y = g y.val.val) :
    center x (globalGerm (model Ω) x s) = Oka.germAt g x.val (hg _) := by
  let a := sectionOfAnalytic Ω ⊤ g (fun z _ ↦ hg z)
  have hs : domainSections Ω ⊤ a = s := Subtype.ext (funext fun y ↦ (he y).symm)
  rw [← hs]
  change Holomorphic.stalkEquiv x ((domainStalk x).symm
    ((model Ω).space.presheaf.germ ⊤ x trivial _)) = _
  rw [← domainStalk_germ,RingEquiv.symm_apply_apply,Holomorphic.stalkEquiv_germ]
  exact Holomorphic.sectionAt_ofAnalytic _ _ _

theorem center_parameter (x : Ω) (i : Fin n) :
    center x (parameter x i) =
      Weierstrass.coordinate (ContinuousLinearEquiv.refl ℂ (H n)) i := by
  let g := fun z : H n ↦ z i - x.val i
  have hg : ∀ z, AnalyticAt ℂ g z := fun z ↦
    (Oka.Grauert.Coordinate.analytic_coord i z).sub analyticAt_const
  have e := center_ofFun x g hg (coord Ω i - (show (domain Ω).Ring ⊤ from (model Ω).scalar (x.val i))) (fun _ ↦ rfl)
  rw [map_sub] at e
  refine e.trans ?_
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z ↦ by
    change (z i + x.val i) - x.val i = (z - 0) i
    rw [add_sub_cancel_right,sub_zero]

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
