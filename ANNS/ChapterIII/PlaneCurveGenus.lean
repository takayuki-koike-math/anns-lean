module

public import ANNS.ChapterIII.PlaneCurveModel
public import ANNS.ChapterIII.PlaneCurveAdjunction

/-! # ANNS Exercise III.3. The genus of a reduced nonsingular plane curve -/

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
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

namespace Equation
variable (f : Equation d) (hd : 1 ≤ d) (hr : Intersection.Reduced f.weil)
    (hs : f.Nonsingular)

include hr hs in
theorem degree_curve : (f.curve hd).degree hpClass = (d : ℤ) := by
  have e : cycle f.weil = primeCycle (f.prime hd) :=
    Subtype.ext (f.single_eq hs hr (f.active_prime hd))
  have he := f.degree_eq
  rwa [e,degree_prime] at he

include hr hs in
theorem canonical_curve :
    canonicalClass (f.curve hd).pure =
      restrictLine (f.curve hd).map (twistClass ((d : ℤ)-3)) :=
  f.canonical_prime (f.smooth hs (f.active_prime hd)) (f.single_eq hs hr (f.active_prime hd))

include hr hs in
theorem genus_relation : 2 * (genus (f.curve hd).atlas : ℤ) - 2 = (d : ℤ)*(d-3) := by
  rw [← canonical_degree (f.curve hd).pure,f.canonical_curve hd hr hs,← Branch.degree_eq,
    twist_class,map_zsmul,f.degree_curve hd hr hs,zsmul_eq_mul,Int.cast_id,mul_comm]

include hd in
theorem solve_genus {g : ℕ} (e : 2 * (g : ℤ) - 2 = (d : ℤ)*(d-3)) :
    g = (d-1)*(d-2)/2 := by
  have he : 2 * (g : ℤ) = ((d:ℤ)-1)*(d-2) := by rw [← sub_add_cancel (2*(g:ℤ)) 2,e]; ring
  by_cases hl : d < 2
  · have h : d = 1 := by omega
    subst d
    norm_num at he ⊢
    omega
  · have h : 2*g = (d-1)*(d-2) := by
      zify [show 1 ≤ d by omega,show 2 ≤ d by omega]
      exact he
    rw [← h,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

include hr hs in
theorem genus_curve : genus (f.curve hd).atlas = (d-1)*(d-2)/2 :=
  solve_genus hd (f.genus_relation hd hr hs)

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
