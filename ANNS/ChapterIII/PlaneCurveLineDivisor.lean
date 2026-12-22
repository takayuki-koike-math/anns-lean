module

public import ANNS.ChapterIII.PlaneCurveLinePrime
public import ANNS.ChapterIII.FatPointIdeal

/-! # ANNS Exercise III.3. A coordinate form cuts its projective line with multiplicity one -/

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

def linePrime (i : Ind) (k : Fin 2) : PrimeSet R :=
  ⟨line (i.succAbove k),(Weil.on_manifold manifold).mpr
    ⟨zeros_hypersurface manifold (Cartier.ne_of_regular (coordLine (i.succAbove k)).regular),line_irreducible i k⟩⟩

theorem line_pull (i : Ind) (k : Fin 2) :
    ClosedChart.pull (panel i).incl (R:=R) (U:=windows i) (panel i).mem
      ((coordLine (i.succAbove k)).localValue i) = Node.coord k := by
  apply Subtype.ext
  funext z
  change (coordLine (i.succAbove k)).coeff i (point (pivot i) z.val) = z.val k
  rw [Equation.coeff,ProjectiveAtlas.point,normalized_mk,lead_vector,inv_one,one_smul,coordLine,
    MvPolynomial.eval_X]
  exact vector_away i z.val k

theorem prime_at_axis (i : Ind) (k : Fin 2) :
    Prime ((coordLine (i.succAbove k)).family.germ (axis i)) := by
  let f := coordLine (i.succAbove k)
  have h := f.germ_assoc (i:=i) ⟨axis i,(panel i).mem 0⟩
  apply h.prime_iff.mpr
  apply (MulEquiv.prime_iff (openStalk (panel i).incl (0 : H 2))).mp
  have e := ClosedChart.germ_pull (panel i).incl (R:=R) (U:=windows i) (panel i).mem
    ((coordLine (i.succAbove k)).localValue i) (0:H 2)
  rw [line_pull] at e
  have he : openStalk (panel i).incl (0:H 2)
      (germAt R ((panel i).mem 0 : axis i ∈ windows i) (f.localValue i)) = Node.parameter 0 k :=
    e.symm
  exact (congrArg Prime he).mpr (PlaneCusp.axis_prime k)

theorem line_weil (i : Ind) (k : Fin 2) :
    (coordLine (i.succAbove k)).weil = single (linePrime i k) := by
  rw [Equation.weil,Equation.divisor,Cartier.toWeil_family]
  exact zeroDivisor_single manifold _ _ rfl (prime_at_axis i k)

theorem prime_class (i : Ind) (k : Fin 2) :
    CurveIndex.lineOf manifold (single (linePrime i k)) = hpClass := by
  rw [← line_weil,(coordLine _).line_class,one_smul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
