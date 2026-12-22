module

public import ANNS.ChapterIII.MarkedNearbySections

/-! # ANNS III.2.71–72. Agreement modulo the stalk at a point spreads along the support of the ideal. -/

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

theorem CongruentAt.propagate {J : DefiningIdeal T} (h : IsComplexManifold R)
    (g : IsComplexManifold T) (e : CongruentAt φ ψ y (J.atPoint y)) :
    ∀ᶠ z in 𝓝 y, z ∈ J.support → CongruentAt φ ψ z (J.atPoint z) := by
  let a := h.chart.patches (ψ.val.base y)
  let U := imageOpen a.i ⊤
  have v : ψ.val.base y ∈ U := ⟨a.center,trivial,a.atCenter⟩
  have w : φ.val.base y ∈ U := e.point.symm ▸ v
  have t (j : Fin a.dim) := e.section_near v (chartSection a.i j)
  filter_upwards [(pre φ U).isOpen.mem_nhds (show y ∈ pre φ U from w),
    (pre ψ U).isOpen.mem_nhds (show y ∈ pre ψ U from v),eventually_all.mpr t] with z hz hq he
  intro u
  exact of_chart (φ := φ) (ψ := ψ) (a₀ := a.i) (y := z) g
    (le_maximalIdeal (J.mem_support.mp u)) hz hq (fun j => he j hz hq)

def AgreeOn (φ ψ : T ⟶ R) (D : FiniteIdeal T) : Prop :=
  ∀ y ∈ D.ideal.support, CongruentAt φ ψ y (D.atPoint y)

theorem CongruentAt.restrict {z : S.space} (i : S ⟶ T)
    (e : CongruentAt φ ψ (i.val.base z) (D.atPoint (i.val.base z))) :
    CongruentAt (i ≫ φ) (i ≫ ψ) z ((D.pull i).atPoint z) := by
  rw [FiniteIdeal.pull_at]
  exact e.precomp i z rfl

theorem AgreeOn.restrict (i : S ⟶ T) (e : AgreeOn φ ψ D) :
    AgreeOn (i ≫ φ) (i ≫ ψ) (D.pull i) := by
  intro z hz
  rw [FiniteIdeal.support_pull] at hz
  exact (e _ hz).restrict i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
