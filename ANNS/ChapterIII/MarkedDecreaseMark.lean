module

public import ANNS.ChapterIII.MarkedExceptionalRestriction

/-! # ANNS III.2.71–72. Lowering a mark along an existing sequence and absorbing its excess in the exceptional product -/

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

namespace Route.Follow

theorem decrease_add (f : r.Follow A (n+m) D) (h : IsComplexManifold R) :
    r.Follow A n (r.exceptionalProduct h ^ m * D) := by
  induction r with
  | chart i =>
    rw [Route.exceptional_chart,one_pow,one_mul]
    exact show D = A.pull i from f
  | @blow R T π Z b =>
    obtain ⟨a,rfl⟩ := f
    have v : AlongCenter A.ideal Z n :=
      fun x => (a x).trans (Ideal.pow_le_pow_right (Nat.le_add_right n _))
    refine ⟨v,?_⟩
    symm
    apply FiniteIdeal.up_eq
    intro y
    rw [FiniteIdeal.total b a,pow_add,mul_assoc,FiniteIdeal.mul_at,FiniteIdeal.pow_at]
    rfl
  | comp r s ih il =>
    obtain ⟨C,u,v⟩ := f
    have w := (s.zero (r.exceptionalProduct h ^ m)).mul (il v (r.manifold h))
    rw [Nat.zero_add,FiniteIdeal.pull_pow] at w
    rw [Route.exceptional_comp,mul_pow,mul_assoc]
    exact (ih u h).comp w

theorem decrease (f : r.Follow A m D) (h : IsComplexManifold R) (v : n ≤ m) :
    r.Follow A n (r.exceptionalProduct h ^ (m-n) * D) := by
  obtain ⟨d,rfl⟩ : ∃ d, m=n+d := ⟨m-n,by omega⟩
  rw [Nat.add_sub_cancel_left]
  exact f.decrease_add h

theorem multiply_lower (f : r.Follow B m E) (h : IsComplexManifold R)
    (v : n ≤ m) (M : FiniteIdeal R) :
    r.Follow (M*B) n (M.pull π * r.exceptionalProduct h ^ (m-n) * E) := by
  rw [mul_assoc]
  have e := (r.zero M).mul (f.decrease h v)
  rwa [Nat.zero_add] at e

theorem factor_lower (f : r.Follow B m E) (h : IsComplexManifold R) (v : n ≤ m)
    (a : r.Follow (M*B) n D) :
    D = M.pull π * r.exceptionalProduct h ^ (m-n) * E :=
  a.unique (f.multiply_lower h v M)

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
