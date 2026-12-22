module

public import ANNS.ChapterIII.PlaneCurveUnits

/-! # ANNS Exercise III.3. The projective zero locus agrees with the local equations as germs -/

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

theorem cover (x : R.space) : ∃ i, x ∈ windows i := ProjectiveAtlas.cover (basis 2) x

def family : Along.Family R where
  germ x := germAt R (cover x).choose_spec (f.localValue (cover x).choose)
  local_eq x := by
    obtain ⟨i,hi⟩ := cover x
    exact ⟨windows i,hi,f.localValue i,fun p => f.local_assoc _ _⟩

theorem germ_assoc (p : windows i) :
    Associated (f.family.germ p.val) (germAt R p.property (f.localValue i)) :=
  f.local_assoc _ _

abbrev locus : Set Plane := Along.zeros f.family

theorem mem_iff (hi : x ∈ windows i) : x ∈ f.locus ↔ f.coeff i x = 0 := by
  let y : windows i := ⟨x,hi⟩
  refine (Along.value_zero_iff (R:=R) (F:=f.family) (U:=windows i) (f:=f.localValue i) (f.germ_assoc (i:=i)) y).trans ?_
  rw [Atlas.value]
  rfl

theorem mk_mem {v : H 3} (h : v ≠ 0) :
    Projectivization.mk ℂ v h ∈ f.locus ↔ MvPolynomial.eval v f.poly = 0 := by
  obtain ⟨i,hi⟩ := cover (Projectivization.mk ℂ v h)
  have hn : v i ≠ 0 := (mem_chartDomain_mk (lead (pivot i)) v h).mp hi
  rw [f.mem_iff hi,f.coeff_mk h,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero hn))]

theorem exists_outside : ∃ x, x ∉ f.locus := by
  by_contra! h
  apply f.nonzero
  apply f.homogeneous.eq_zero_of_forall_eval_eq_zero
  have he (v : H 3) (hv : v ≠ 0) := (f.mk_mem hv).mp (h _)
  intro v
  by_cases hv : v = 0
  · have ht := f.homogeneous.eval_smul 0 (1 : H 3)
    rw [zero_smul,he 1 one_ne_zero,mul_zero] at ht
    exact hv.symm ▸ ht
  exact he v hv

theorem regular : Cartier.RegularFamily f.family := by
  apply Cartier.regular_of_ne manifold
  intro p hp
  obtain ⟨x,hx⟩ := f.exists_outside
  have e := Along.zero_on manifold isPreconnected_univ (mem_univ _) hp x (mem_univ _)
  exact hx (fun h => h.ne_zero e)

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
