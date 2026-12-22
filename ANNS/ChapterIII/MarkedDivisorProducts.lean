module

public import ANNS.ChapterIII.MarkedDivisorPrime

/-! # ANNS III.2.71–72. Translating sums of prime divisors into products of their actual ideal sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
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

namespace Divisorial
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal
open Cartier.Twist
variable {P Q : Weil.Component R} {L₁ L₂ : Weil.Divisor R}
    {f g : Along.Family R}
variable {c : ι ↪ Weil.Component R}
open Monomial
variable [Fintype ι]

omit [Fintype ι] in
theorem stalk_prod (a : ι → FiniteIdeal R) (s : Finset ι) (x : R.space) :
    (∏ i ∈ s, a i).atPoint x = ∏ i ∈ s, (a i).atPoint x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,FiniteIdeal.one_at]
  | @insert i s hi l =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,FiniteIdeal.mul_at,l]

def product (h : IsComplexManifold R) (c : ι ↪ Weil.Component R) (u : ι → ℕ) : FiniteIdeal R :=
  ∏ i, primeIdeal h (c i) ^ u i

def labels (c : ι ↪ Weil.Component R) : ι → Set R.space :=
  fun i => (c i).val

theorem product_at (h : IsComplexManifold R) (c : ι ↪ Weil.Component R)
    (u : ι → ℕ) (x : R.space) :
    (product h c u).atPoint x = term (labels c) x u := by
  rw [product,stalk_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [FiniteIdeal.pow_at]
  rfl

theorem product_divisor (h : IsComplexManifold R) (c : ι ↪ Weil.Component R) (u : ι → ℕ) :
    Describes h (product h c u) (∑ i, u i • Principal.single (c i)) :=
  Describes.prod (fun i => (prime_describes h (c i)).pow (u i)) _

theorem expand (a : Describes h A L₁) (c : ι ↪ Weil.Component R)
    (e : Weil.through L₁ x ⊆ range c) :
    A.atPoint x = term (labels c) x (fun i => (L₁.val (c i)).toNat) := by
  rw [← product_at h]
  apply a.stalk (product_divisor _ _ _)
  intro P hx
  by_cases hp : P ∈ range c
  · obtain ⟨i,rfl⟩ := hp
    rw [coeff_here]
    exact (Int.toNat_of_nonneg (a.nonneg _)).symm
  have z : L₁.val P = 0 := by
    by_contra ne
    exact hp (e ⟨ne,hx⟩)
  rw [z,coeff_sum]
  symm
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun eq => hp ⟨i,eq.symm⟩


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
