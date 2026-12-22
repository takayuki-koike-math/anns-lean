module

public import ANNS.ChapterIII.MarkedDivisorArithmetic

/-! # ANNS III.2.71–72. The reduced ideal of a globally irreducible hypersurface has coefficient one -/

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

def primeIdeal (h : IsComplexManifold R) (P : Weil.Component R) : FiniteIdeal R :=
  ⟨vanishing R P.val,(coherent_of_invertible (example_2_31_i h)
    (invertible_hypersurface (hyper h P))).1⟩

theorem prime_divisor (h : IsComplexManifold R) (P : Weil.Component R) :
    zeroDivisor h (equation_ne h P) = Principal.single P := by
  have e := (equation_zeros h P).symm
  rw [single_component h (equation_ne h P) P e]
  obtain ⟨x,hx⟩ := P.nonempty
  obtain ⟨p,hp,hl⟩ := exists_local_prime h (P := P) hx
  have v : amount (Principal.equation h P) P = 1 := by
    change (zeroDivisor h (equation_ne h P)).val P = _
    rw [local_amount h (equation_ne h P) hp hl,
      emult_one (generator_squarefree (hyper h P) (equation_span h P x))
        hp ((lies_iff h P p).mp hl)]
    rfl
  rw [v,one_smul]

theorem prime_describes (h : IsComplexManifold R) (P : Weil.Component R) :
    Describes h (primeIdeal h P) (Principal.single P) :=
  ⟨Principal.equation h P,equation_ne h P,prime_divisor h P,equation_span h P⟩

def coeff (P : Weil.Component R) : Weil.Divisor R →+ ℤ where
  toFun M := M.val P
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_sum [Fintype ι] (c : ι ↪ Weil.Component R)
    (u : ι → ℕ) (P : Weil.Component R) :
    (∑ i, u i • Principal.single (c i)).val P = ∑ i, if P = c i then (u i : ℤ) else 0 := by
  change coeff P _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul]
  change _ • (Principal.single (c i)).val P = _
  rw [Principal.single_apply,nsmul_eq_mul]
  split <;> simp

theorem coeff_here [Fintype ι] (c : ι ↪ Weil.Component R) (u : ι → ℕ) (i : ι) :
    (∑ j, u j • Principal.single (c j)).val (c i) = u i := by
  rw [coeff_sum]
  simp


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
