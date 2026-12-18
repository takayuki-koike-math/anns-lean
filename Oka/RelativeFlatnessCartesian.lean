module

public import Oka.RelativeFlatnessRegular
public import Oka.FibreDimensionCartesian

/-! The local ring of a closed fibre is invariant under arbitrary analytic base change, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.RelativeFlatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk StalkRing StalkModule Forster Presentation Depth RegularSequence AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {x : X} {y : Y} {f : X ⟶ Y}
variable {M L N K : SheafOfModules.{0} X.R} {n d k : ℕ} {U V : Opens X}
variable {I J : Type} [Fintype I] [Fintype J]
attribute [local instance] StalkModule.structureAt
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {w : W}

open IsLocalRing

theorem fibreCut_eq (f : X ⟶ Y) (x : X) {y : Y} (e : f.base x = y) :
    IdealFamily.pulled f.lift (TraceFormal.pointIdeal Y.T y) x = fibreCut f x := by
  subst y
  rw [BaseChange.fibre_pulled,fibre_ideal,StalkRing.maximal_eq Y.T Y.atlas]
  rfl

def cartesian_slice (sq : IsPullback j g f i) (w : W) :
    SliceRing f (j.base w) ≃+* SliceRing g w := by
  have h := BaseChange.fibre_rings sq (g.base w) ⟨w,rfl⟩
  let e := RingEquiv.ofBijective _ h
  exact ((Ideal.quotEquivOfEq (fibreCut_eq f (j.base w) (base_apply sq.w w))).symm.trans e).trans
    (Ideal.quotEquivOfEq (fibreCut_eq g w rfl))

theorem RegularAt.cartesian (sq : IsPullback j g f i) (t : RegularAt f n (j.base w)) :
    RegularAt g n w := by
  let _ := sliceLocal f (j.base w)
  let _ := sliceLocal g w
  exact ⟨BaseChange.stable sq w t.1,move_parameters (cartesian_slice sq w) t.2⟩

theorem RegularFamily.cartesian (sq : IsPullback j g f i) (a : RegularFamily f) :
    RegularFamily g := by
  intro w
  obtain ⟨n,t⟩ := a (j.base w)
  refine ⟨n,?_⟩
  filter_upwards [(j.base.hom.continuous.continuousAt (x := w)).eventually t] with z u
  exact RegularAt.cartesian sq u
end Oka.Grauert.AnalyticSpace.RelativeFlatness
