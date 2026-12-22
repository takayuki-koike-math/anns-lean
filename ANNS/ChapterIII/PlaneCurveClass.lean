module

public import ANNS.ChapterIII.PlaneCurveDivisor

/-! # ANNS Exercise III.3. The divisor of a nonzero form of degree d represents O(d) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}
namespace Equation
variable (f : Equation d)

open Cartier Cartier.Twist CurveIndex

def hpFrames : ChangeIndex (X:=ambient) hyperplane windows where
  index := pivot
  le _ := le_rfl

theorem cochain_eq : cochain (R:=R) (S:=windows) f.defines =
    (d • pulled (X:=ambient) (A:=standard 2) hyperplane hpFrames : Comparison.A (standard 2).units windows 1) := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  let T := meet (X:=ambient) windows ![i,j]
  have a : T ≤ windows i := fun _ hy => hy 0
  have b : T ≤ windows j := fun _ hy => hy 1
  change Additive.ofMul (Eqn.change (f.defines i) (f.defines j) a b) =
    d • (pulled (X:=ambient) (A:=standard 2) hyperplane hpFrames ![i,j])
  rw [eq_change]
  apply readUnit_ext (X:=ambient) (A:=standard 2)
  intro y
  rw [read_pow,pulled_value]
  change (unit a b ^ d).val.val y = (hyperplane.data.transition (pivot i) (pivot j) y.val).val 0 0 ^ d
  refine (Atlas.value (A:=standard 2) _ y).symm.trans ?_
  rw [Units.val_pow_eq_pow_val,map_pow,unit_value]

theorem picard : pic f.divisor = d • hpClass := by
  apply (remark_3_104 _).injective
  rw [map_nsmul,pic_cech cover_windows f.defines]
  change _ = d • cechIso (standard 2) (bundleClass hyperplane)
  rw [pulled_cech (X:=ambient) (A:=standard 2) hyperplane hpFrames cover_windows,← map_nsmul,← class_power (X:=ambient) (A:=standard 2) (W:=windows)]
  exact congrArg _ (by congr 1; exact f.cochain_eq)

theorem line_class : lineOf manifold f.weil = d • hpClass := by
  change pic (ofWeil manifold (toWeil manifold f.divisor)) = _
  rw [ofWeil_toWeil,f.picard]

theorem divisor_iso :
    HolBundle.Isomorphic (bundle (standard 2) f.divisor) (Tautological.twist (basis 2) d) := by
  rw [← Line.eq_iff,bundle_class,f.picard,Tautological.twist_nonneg,power_class]

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
