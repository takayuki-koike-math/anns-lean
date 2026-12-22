module

public import ANNS.ChapterIII.MarkedValuesMorphism

/-! # ANNS III.2.71–72. Coordinate germs recover all sufficiently close points in a manifold chart. -/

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

variable [LocallyRingedSpace.IsOpenImmersion a₀.val]

theorem valueNear_chart (v : x ∈ imageOpen a₀ ⊤) :
    ∀ᶠ z in 𝓝 x, ∃ p : Ω, a₀.val.base p = z ∧ valueVector (chartGerm a₀ x v) z = p.val := by
  let U := imageOpen a₀ ⊤
  have h (j : Fin m) := valueNear_section (R := R) v (chartSection a₀ j) rfl
  filter_upwards [U.isOpen.mem_nhds v,eventually_all.mpr h] with z hz he
  obtain ⟨p,_,hp⟩ := hz
  change a₀.val.base p = z at hp
  subst z
  exact ⟨p,rfl,funext fun j => (he j ⟨p,trivial,rfl⟩).trans (chart_value a₀ p j)⟩

theorem valueNear_mapped_chart (e : φ.val.base y = x) (v : x ∈ imageOpen a₀ ⊤) :
    ∀ᶠ z in 𝓝 y, ∃ p : Ω, a₀.val.base p = φ.val.base z ∧
      valueVector (fun j => pointMap φ y e (chartGerm a₀ x v j)) z = p.val := by
  have t : Tendsto φ.val.base (𝓝 y) (𝓝 x) := by
    subst x
    exact φ.val.base.hom.continuous.continuousAt
  have h (j : Fin m) := valueNear_map φ y e (chartGerm a₀ x v j)
  filter_upwards [t.eventually (valueNear_chart v),eventually_all.mpr h] with z hz he
  obtain ⟨p,r,l⟩ := hz
  exact ⟨p,r,(funext he).trans l⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
