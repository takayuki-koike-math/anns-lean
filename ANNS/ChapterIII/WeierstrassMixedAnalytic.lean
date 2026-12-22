module

public import ANNS.ChapterIII.AnalyticPolynomialArrangements
public import ANNS.ChapterIII.WeierstrassPolynomialTests

/-! # Complex polynomial systems on an open coordinate domain

Multivariate polynomial evaluation is holomorphic. Its real and imaginary
parts are polynomials in the underlying real coordinates.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Filter TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.MixedPolynomialSystem
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k : ℕ}

def locus (V : Opens (H k)) (P : MvPolynomial (Fin k) ℂ) : Set V :=
  {x | MvPolynomial.aeval x.val P = 0}

def common (V : Opens (H k)) {r : ℕ} (P : Fin r → MvPolynomial (Fin k) ℂ) : Set V :=
  {x | ∀ j, MvPolynomial.aeval x.val (P j) = 0}

private theorem good (V : Opens (H k)) (P : MvPolynomial (Fin k) ℂ) (x : V) :
    (Atlas.domain V).Good (fun y => MvPolynomial.aeval y.val P) x := by
  apply (Atlas.domain_iff (u := fun z : H k => MvPolynomial.aeval z P) (fun _ => rfl)).mpr
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    exact hp.mul ((ContinuousLinearMap.proj j : H k →L[ℂ] ℂ).analyticAt x.val)

theorem analytic (V : Opens (H k)) (P : MvPolynomial (Fin k) ℂ) :
    AnalyticSubset (Atlas.domain V).object (locus V P) := by
  apply Branches.analytic_all.mpr
  intro (x : V)
  exact Branches.of_good_single (L := Atlas.domain V) (P := locus V P)
    (good V P x) (Eventually.of_forall fun _ => Iff.rfl)

theorem analytic_common (V : Opens (H k)) {r : ℕ} (P : Fin r → MvPolynomial (Fin k) ℂ) :
    AnalyticSubset (Atlas.domain V).object (common V P) := by
  apply Branches.analytic_all.mpr
  intro (x : V)
  exact Branches.of_good (L := Atlas.domain V) (P := common V P)
    (g := fun (j : Fin r) (y : V) => MvPolynomial.aeval y.val (P j))
    (fun j => good V (P j) x) (Eventually.of_forall fun _ => Iff.rfl)

theorem polynomial (P : MvPolynomial (Fin k) ℂ) :
    IsPolyC (fun x : H k => MvPolynomial.aeval x P) := by
  apply poly_eval (a := fun x : H k => x) _ P
  intro j
  let L : H k →L[ℝ] ℂ := ContinuousLinearMap.proj j
  exact ⟨IsRealPolynomial.linear (Complex.reCLM.comp L),IsRealPolynomial.linear (Complex.imCLM.comp L)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.MixedPolynomialSystem
