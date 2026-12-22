module

public import ANNS.ChapterIII.MarkedPrincipalizationFinite
public import ANNS.ChapterIII.SurfaceContactBoundary

/-! # ANNS III.2.71–72. A proper principal ideal contained set-theoretically in a prime divisor. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

open Reduction
open SurfaceDescent.Curve SurfaceDescent
open scoped ENat
variable {A B : FiniteIdeal R} {D E : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space} {K Z₀ : Set R.space}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
open Dimension
open PointPrincipal
open Components
open Branches

theorem principal_below_prime {B : Type} [CommRing B] [IsDomain B] {P Q : Ideal B}
    (p : P.IsPrime) (nz : P ≠ ⊥) (a : P.IsPrincipal) (b : Q.IsPrincipal) (q : Q ≠ ⊤)
    (e : P ≤ Q.radical) : Q ≤ P := by
  obtain ⟨s,hs⟩ := (Submodule.isPrincipal_iff _).mp a
  obtain ⟨v,hv⟩ := (Submodule.isPrincipal_iff _).mp b
  change P = Ideal.span {s} at hs
  change Q = Ideal.span {v} at hv
  obtain ⟨n,t⟩ := e (hs.ge (Ideal.mem_span_singleton_self s))
  rw [hs] at p ⊢
  rw [hv] at t q ⊢
  have h : s ≠ 0 := by
    intro r
    exact nz (hs.trans (by rw [r,Ideal.span_singleton_zero]))
  have hp := (Ideal.span_singleton_prime h).mp p
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
  by_contra hn
  exact q (Ideal.span_singleton_eq_top.mpr (divides_prime_power hp hn
    (Ideal.mem_span_singleton.mp t)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
