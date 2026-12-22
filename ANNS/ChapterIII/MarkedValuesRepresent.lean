module

public import ANNS.ChapterIII.MarkedCommonContact
public import ANNS.ChapterIII.ContinuousSectionValues

/-! # ANNS III.2.71–72. Continuous complex values representing local ring elements near a point. -/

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

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {u₀ v₀ : LocalRing R x}

/-- A representative of a local ring element as a function to complex numbers. -/
structure ValueRep (R : LocRingSpC) (x : R.space) (u : LocalRing R x) where
  domain : Opens R.space
  here : x ∈ domain
  sectionOn : Sections R.space domain
  germ : germAt R here sectionOn = u

def representativeAt (u : LocalRing R x) : ValueRep R x u := by
  have t : Nonempty (ValueRep R x u) := by
    obtain ⟨U,hx,s,e⟩ := R.space.presheaf.exists_germ_eq u
    exact ⟨⟨U,hx,s,e⟩⟩
  exact Classical.choice t

def valueNear (u : LocalRing R x) (z : R.space) : ℂ :=
  ReducedFunctions.eval (R := R) (representativeAt u).sectionOn z

theorem germ_spreads (p : x ∈ U) (q : x ∈ V)
    (s : Sections R.space U) (t : Sections R.space V)
    (e : germAt R p s = germAt R q t) :
    ∀ᶠ z in 𝓝 x, ∀ (i : z ∈ U) (j : z ∈ V), germAt R i s = germAt R j t := by
  obtain ⟨W,hx,i,j,h⟩ := R.space.presheaf.germ_eq x p q _ _ e
  filter_upwards [W.isOpen.mem_nhds hx] with z hz
  intro a b
  exact (R.space.presheaf.germ_res_apply i z hz s).symm.trans
    ((congrArg (germAt R hz) h).trans (R.space.presheaf.germ_res_apply j z hz t))

theorem valueNear_section (p : x ∈ U) (s : Sections R.space U)
    (e : germAt R p s = u₀) :
    ∀ᶠ z in 𝓝 x, ∀ i : z ∈ U, valueNear u₀ z = R.germValue z (germAt R i s) := by
  let a := representativeAt u₀
  filter_upwards [a.domain.isOpen.mem_nhds a.here,
    germ_spreads a.here p a.sectionOn s (a.germ.trans e.symm)] with z hz h
  intro i
  change ReducedFunctions.eval (R := R) a.sectionOn z = _
  rw [ReducedFunctions.eval,dite_eq_left (show z ∈ a.domain from hz),← h hz i]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
