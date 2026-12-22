module

public import ANNS.ChapterIII.MarkedDivisorCompare

/-! # ANNS III.2.71–72. Multiplicities, support, and finite products of invertible ideals -/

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

namespace Describes

theorem zeros_eq (e : ∀ x, A.atPoint x = Ideal.span {f.germ x}) :
    zeros f = A.ideal.support := by
  ext y
  rw [DefiningIdeal.mem_support]
  change ¬ IsUnit (f.germ y) ↔ A.atPoint y ≠ ⊤
  rw [e,ne_eq,Ideal.span_singleton_eq_top]

theorem support (a : Describes h A L₁) : Weil.support L₁ = A.ideal.support := by
  obtain ⟨f,u,rfl,e⟩ := a
  rw [Principal.support h u]
  exact zeros_eq e

theorem nonneg (a : Describes h A L₁) : Weil.Effective L₁ := by
  obtain ⟨f,u,rfl,_⟩ := a
  exact Principal.effective h u

theorem nonzero (a : Describes h A L₁) (P : Weil.Component R) :
    L₁.val P ≠ 0 ↔ P.val ⊆ A.ideal.support := by
  obtain ⟨f,u,rfl,e⟩ := a
  rw [← zeros_eq e]
  exact amount_ne h u P

theorem one (h : IsComplexManifold R) : Describes h 1 0 := by
  obtain ⟨L,a⟩ := describes h (FiniteIdeal.one_invertible R)
  have e : L = 0 := by
    apply Weil.ext
    intro P
    by_contra w
    obtain ⟨x,hx⟩ := P.nonempty
    exact (1 : FiniteIdeal R).ideal.mem_support.mp ((a.nonzero P).mp w hx)
      ((FiniteIdeal.one_at x).trans Ideal.one_eq_top)
  rwa [← e]

theorem mul (a : Describes h A L₁) (b : Describes h B L₂) :
    Describes h (A*B) (L₁+L₂) := by
  obtain ⟨f,u,rfl,e⟩ := a
  obtain ⟨g,v,rfl,z⟩ := b
  refine ⟨f.mul g,mul_ne h u v,zeroDivisor_mul h u v,?_⟩
  intro x
  rw [FiniteIdeal.mul_at,e,z,Ideal.span_singleton_mul_span_singleton]
  rfl

theorem pow (a : Describes h A L₁) (n : ℕ) : Describes h (A ^ n) (n • L₁) := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; exact one h
  | succ n l => rw [pow_succ,succ_nsmul]; exact l.mul a

theorem prod {B : ι → FiniteIdeal R} {L : ι → Weil.Divisor R}
    (v : ∀ i, Describes h (B i) (L i)) (s : Finset ι) :
    Describes h (∏ i ∈ s, B i) (∑ i ∈ s, L i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact one h
  | @insert i s hi l =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (v i).mul l

end Describes


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
