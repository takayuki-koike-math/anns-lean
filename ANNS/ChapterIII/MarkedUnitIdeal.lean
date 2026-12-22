module

public import ANNS.ChapterIII.MarkedResidualSurface

/-! # ANNS III.2.71–72. Multiplicative structure and invertible factors for finite analytic ideals -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}

namespace FiniteIdeal

instance : One (FiniteIdeal R) := ⟨equation 1⟩

@[simp] theorem one_at (x : R.space) : (1 : FiniteIdeal R).atPoint x = 1 := by
  change (equation (R := R) 1).atPoint x = _
  rw [equation_at,map_one,Ideal.span_singleton_one,Ideal.one_eq_top]

instance : CommMonoid (FiniteIdeal R) where
  one := 1
  mul := (· * ·)
  npow n A := A ^ n
  one_mul A := ext fun x => by rw [mul_at,one_at,one_mul]
  mul_one A := ext fun x => by rw [mul_at,one_at,mul_one]
  mul_assoc A B C := ext fun x => by simp only [mul_at,mul_assoc]
  mul_comm A B := ext fun x => by rw [mul_at,mul_at,mul_comm]
  npow_zero A := ext fun x => by
    change (A ^ 0).atPoint x = (1 : FiniteIdeal R).atPoint x
    rw [pow_at,pow_zero,one_at]
  npow_succ n A := ext fun x => by
    change (A ^ (n+1)).atPoint x = (A ^ n * A).atPoint x
    rw [pow_at,mul_at,pow_at,pow_succ]

theorem pull_one (π : T ⟶ R) : (1 : FiniteIdeal R).pull π = 1 := by
  apply ext
  intro y
  rw [pull_at,one_at,one_at,Ideal.one_eq_top,Ideal.map_top,Ideal.one_eq_top]

theorem one_invertible (R : LocRingSpC) :
    Modules.Invertible (1 : FiniteIdeal R).ideal.asModule := by
  apply line_iff.mp
  intro x
  refine ⟨⊤,trivial,1,?_,?_⟩
  · intro y
    rw [map_one]
    exact one_mem _
  intro y
  change (1 : FiniteIdeal R).atPoint y.val = _
  rw [one_at,map_one,Ideal.span_singleton_one,Ideal.one_eq_top]

theorem mul_invertible (a : Modules.Invertible A.ideal.asModule)
    (b : Modules.Invertible B.ideal.asModule) :
    Modules.Invertible (A*B).ideal.asModule := by
  apply line_iff.mp
  change Line (A*B).atPoint
  rw [show (A*B).atPoint = fun x => A.atPoint x * B.atPoint x from funext (mul_at A B)]
  exact (line_iff.mpr a).mul (line_iff.mpr b)

theorem pow_invertible (a : Modules.Invertible A.ideal.asModule) (n : ℕ) :
    Modules.Invertible (A^n).ideal.asModule := by
  induction n with
  | zero => rw [pow_zero]; exact one_invertible _
  | succ d ih => rw [pow_succ]; exact mul_invertible ih a

theorem cancel (a : Modules.Invertible M.ideal.asModule) (e : M * A = M * B) : A = B := by
  apply ext
  intro x
  have t := congrArg (fun C : FiniteIdeal R => C.atPoint x) e
  rw [mul_at,mul_at] at t
  obtain ⟨s,z,f⟩ := (line_iff.mpr a).generator x
  rw [← divide_cancel z f (A.atPoint x),t,divide_cancel z f]

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
