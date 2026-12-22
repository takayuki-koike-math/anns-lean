module

public import ANNS.ChapterIII.MarkedDivisorPlane

/-! # ANNS III.2.71–72. The same local coordinate cannot represent two different global prime divisors -/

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
variable {W : Set R.space}
open Branches
attribute [local instance] Patch.immersion
variable {p : Ω} {s₀ : Finset (Fin m)} {a₀ : Patch R x}
    {i : model Ω ⟶ R} {B₀ : Set (model Ω).space}

variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem slot (a : InChart Z i p s₀)
    (b : Smooth R P.val) (v : P.val ⊆ Z)
    (h : IsComplexManifold R) (hp : i.val.base p ∈ P.val) :
    ∃ j ∈ s₀, (vanishing (model Ω) (i.val.base ⁻¹' P.val)).atPoint p =
        Ideal.span {parameter p j} ∧
      ∀ᶠ q in 𝓝 p, i.val.base q ∈ P.val ↔ q.val j = p.val j := by
  have u := OpenRestriction.smooth (b := i) b
  obtain ⟨k,w⟩ := u.2 _ hp
  have d : Modules.Invertible (vanishing (model Ω) (i.val.base ⁻¹' P.val)).asModule := by
    rw [← IdentityGluing.vanishing_pull]
    exact invertible_pull i (invertible_hypersurface (hyper h P))
  obtain ⟨j,hj,e⟩ := plane_equation p s₀ (by
    filter_upwards [a] with q hq
    exact fun e => hq.mp (v e)) w d
  exact ⟨j,hj,e,plane_near p j u.1 e⟩

theorem local_coincidence (h : IsComplexManifold R) (hp : i.val.base p ∈ P.val)
    (e : (vanishing (model Ω) (i.val.base ⁻¹' P.val)).atPoint p =
         (vanishing (model Ω) (i.val.base ⁻¹' Q.val)).atPoint p) : P = Q := by
  rw [← IdentityGluing.vanishing_pull,← IdentityGluing.vanishing_pull,
    extended_stalk,extended_stalk] at e
  have u := (Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp i p))
    (fun J => J.comap_map_of_bijective _ (openStalk i p).bijective)) e
  obtain ⟨s,hs,v⟩ := exists_local_prime h (P := P) hp
  exact local_unique h hs v (u.ge.trans v)


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
