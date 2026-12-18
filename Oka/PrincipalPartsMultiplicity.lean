module

public import Oka.PrincipalPartsDimension
public import Oka.PrincipalPartsPolynomialBase

/-! Geometric interpretation of the lexicographic upper loci and analytic multiplicity loci with a fibre dimension bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.PrincipalParts
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing ComplexStalk RegularSequence BaseChange FibreDimension HilbertSamuel
variable {W X Y Z U V : AnalyticSpace}
variable {f : X ⟶ Y} {p q : W ⟶ X} {s : X ⟶ W}
variable {j : U ⟶ W} {g : U ⟶ pt} {a : U ⟶ X} {x : X} {y : Y} {z : U}
variable {M L : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} W.R}
variable {n d k : ℕ}
variable {H : X → ℕ → ℕ} {K E : Set X}

open AnalyticDimension
open scoped ENat

theorem relative_degree (f : X ⟶ Y) (m : Coherent X.R M) (t : x ∈ moduleSupport M) :
    ((poly (relativeLength f M x)).natDegree : WithBot ℕ∞) =
      localDim X.A (moduleSupport M ∩ fibreSet f x) x := by
  rw [← relative_dimension f m]
  symm
  apply dimension_of_ne
  intro e
  have v := ((relative_profile f m).law x).formula
  rw [e,Polynomial.leadingCoeff_zero,zero_mul] at v
  exact ((relative_multiplicity_pos f m x).mpr t).ne' (Nat.cast_eq_zero.mp v)

theorem large_iff (f : X ⟶ Y) (m : Coherent X.R M) (d r : ℕ) (x : X) :
    x ∈ largeOn f M d r ↔ x ∈ moduleSupport M ∧
      (d < localDim X.A (moduleSupport M ∩ fibreSet f x) x ∨
       d = localDim X.A (moduleSupport M ∩ fibreSet f x) x ∧
         r ≤ HilbertSamuel.multiplicity (relativeLength f M x)) := by
  apply and_congr_right
  intro t
  rw [← relative_degree f m t,Nat.cast_lt,Nat.cast_inj]
  exact Prod.Lex.toLex_le_toLex

theorem large_zero (f : X ⟶ Y) (m : Coherent X.R M) (d : ℕ) :
    largeOn f M d 0 = onSet f (moduleSupport M) d := by
  ext x
  rw [large_iff f m]
  apply and_congr_right
  intro _
  simp only [Nat.zero_le,and_true]
  exact ⟨fun t => t.elim (fun v => v.le) (fun v => v.le),fun t => t.lt_or_eq⟩

theorem at_dimension (f : X ⟶ Y) (m : Coherent X.R M) (d r : ℕ)
    (l : ∀ x ∈ moduleSupport M, localDim X.A (moduleSupport M ∩ fibreSet f x) x ≤ d) :
    AnalyticSubset X.A {x ∈ moduleSupport M |
      localDim X.A (moduleSupport M ∩ fibreSet f x) x = d ∧
      r ≤ HilbertSamuel.multiplicity (relativeLength f M x)} := by
  have e : largeOn f M d r = {x ∈ moduleSupport M |
      localDim X.A (moduleSupport M ∩ fibreSet f x) x = d ∧
      r ≤ HilbertSamuel.multiplicity (relativeLength f M x)} := by
    ext x
    rw [large_iff f m]
    exact and_congr_right fun t => by simp only [(l x t).not_gt,false_or,eq_comm]
  rw [← e]
  exact large_analytic f m d r
end Oka.Grauert.AnalyticSpace.PrincipalParts
