module

public import ANNS.ChapterIII.MarkedThresholdDimensionBound

/-! # ANNS III.2.71–72. Divisibility of two germs using just the Weil coefficients through their point -/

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

theorem germ_dvd (h : IsComplexManifold R)
    (u : NonvanishingGerms f) (v : NonvanishingGerms g)
    (e : ∀ P : Weil.Component R, x ∈ P.val →
      (zeroDivisor h u).val P ≤ (zeroDivisor h v).val P) :
    f.germ x ∣ g.germ x := by
  obtain ⟨_,hd,hu⟩ := (corollary_2_5 h).2 x
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (u x)).mpr
  intro p hp
  by_cases ht : p ∣ f.germ x
  · obtain ⟨P,hl,_⟩ := global_prime h u hp ht
    have hm := point_mem hp hl
    rw [prime_order (hyper h P) P.property.2.1 f hm hp hl,
      prime_order (hyper h P) P.property.2.1 g hm hp hl]
    exact (order_le h u v P).mp (e P hm)
  rw [emultiplicity_eq_zero.mpr ht]
  exact bot_le

def Describes (h : IsComplexManifold R) (A : FiniteIdeal R) (L₁ : Weil.Divisor R) : Prop :=
  ∃ f : Along.Family R, ∃ u : NonvanishingGerms f,
    zeroDivisor h u = L₁ ∧ ∀ x, A.atPoint x = Ideal.span {f.germ x}

theorem describes (h : IsComplexManifold R) (a : Modules.Invertible A.ideal.asModule) :
    ∃ L₁, Describes h A L₁ := by
  obtain ⟨D,⟨e,t⟩,_⟩ := invertible_iff_cartier.mp a
  refine ⟨_,zeroFamily e,ne_of_regular (zero_regular e),rfl,?_⟩
  intro x
  change A.ideal.atPoint x = _
  rw [t,ideal_stalk]

theorem Describes.le (a : Describes h A L₁) (b : Describes h B L₂)
    (e : ∀ P : Weil.Component R, x ∈ P.val → L₁.val P ≤ L₂.val P) :
    B.atPoint x ≤ A.atPoint x := by
  obtain ⟨f,u,rfl,t⟩ := a
  obtain ⟨g,v,rfl,z⟩ := b
  rw [t,z,Ideal.span_singleton_le_span_singleton]
  exact germ_dvd h u v e

theorem Describes.stalk (a : Describes h A L₁) (b : Describes h B L₂)
    (e : ∀ P : Weil.Component R, x ∈ P.val → L₁.val P = L₂.val P) :
    A.atPoint x = B.atPoint x :=
  le_antisymm (b.le a (fun P hp => (e P hp).ge)) (a.le b (fun P hp => (e P hp).le))


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
