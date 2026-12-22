module

public import ANNS.ChapterIII.AdjunctionCech
public import ANNS.ChapterIII.AdjunctionInclusion

/-! # ANNS III.2.145 and Exercise III.3(i). The derivative of a vanishing section valued in the restricted line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X)
    (L : HolBundle.Object A 1) (s : ∀ x,L.V x)

def ontoLine (y : Y) : (TA a).V (F y) →ₗ[ℂ] L.V (F y) :=
  ((conormal a F L s y y).toLinearMap.comp ((TA a).data.read (F y) (F y))).smulRight
    (L.data.write (chooseFrame F L y) (F y) (Pi.single 0 1))

theorem change_read {n : ℕ} (d : A.Pure n) {i j x : X} (hi : x ∈ (d.coord i).source)
    (hj : x ∈ (d.coord j).source) (v : (TA d).V x) :
    d.velocity i j x ((TA d).data.read i x v) = (TA d).data.read j x v := by
  rw [← Tangent.coordinate d i j hi hj,(TA d).data.transition_apply (i:=j) (j:=i) hj hi,
    (TA d).data.write_read (i:=i) hi]


variable {a b F L s} (c : RegularZero (B:=B) a F L s) {p y : Y}

include c in
theorem ontoLine_coord (hy : y ∈ window a b F L p) (v : (TA a).V (F y)) :
    L.data.read (chooseFrame F L p) (F y) (ontoLine a F L s y v) 0 =
      conormal a F L s p y ((TA a).data.read (F p) (F y) v) := by
  have he := normal_change a s (c.good _) (c.zero _) hy.2.2 (L.data.cover _).choose_spec
    hy.2.1 (a.mem (F y)) ((TA a).data.read (F p) (F y) v)
  rw [change_read a hy.2.1 (a.mem (F y))] at he
  refine Eq.trans ?_ he.symm
  change L.data.read _ _ (conormal a F L s y y ((TA a).data.read (F y) _ v) •
    L.data.write _ _ (Pi.single 0 1)) 0 = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm,factor_basis L hy.2.2 (L.data.cover _).choose_spec]
  rfl

theorem ontoLine_holomorphic (b : B.Pure 1) :
    ((TA a).data.pullObject c.immersion.regular).data.IsMap (backLine c L).data
      (ontoLine a F L s) := by
  apply (((TA a).data.pullObject c.immersion.regular).data.map_iff (backLine c L).data).mpr
  apply BundleSections.compatible_of_good
  intro v y hv
  have hy := window_mem a b F L y
  apply (pull_good L c.immersion.regular (i:=chooseFrame F L y) (y:=y) hy.2.2 _).mpr
  apply good_pi.mpr
  intro i
  rw [Subsingleton.elim i 0]
  have h₁ := (pull_good (TA a) c.immersion.regular (i:=F y) (y:=y) hy.2.1 v).mp hv
  apply ((conormal_good c hy).clm_apply h₁).congr
  filter_upwards [(window_open c b y).eventually_mem hy] with z hz
  exact (ontoLine_coord c hz (v z)).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction