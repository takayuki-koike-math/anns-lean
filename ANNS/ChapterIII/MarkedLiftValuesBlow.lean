module

public import ANNS.ChapterIII.MarkedLiftValuesAway

/-! # ANNS III.2.71–72. Congruence modulo a total transform descends to the controlled transform on the blowup. -/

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

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
    {z : S.space} {f f' : S ⟶ T} {Q₀ : Ideal (LocalRing S z)}

theorem CongruentAt.blow (h : IsComplexManifold R) (b : Stage π Z)
    (r₁ : Route f' k) (u : Q₀ ≤ maximalIdeal (LocalRing S z))
    (e : CongruentAt (f ≫ π) (f' ≫ π) z ((extendIdeal f (exceptional π Z)).atPoint z * Q₀)) :
    CongruentAt f f' z Q₀ := by
  by_cases v : π.val.base (f.val.base z) ∈ Z
  · obtain ⟨m,n,⟨a⟩⟩ := Adapted.form h b.smooth b.over.downstairs v
    obtain ⟨c⟩ := panel_at a (RegularCenter.universal b) (y := f.val.base z) rfl
    exact congruent_panel h b r₁ c u e
  exact congruent_away b.over v (e.mono Ideal.mul_le_right)

theorem AgreeOn.divide_exceptional (h : IsComplexManifold R) (b : Stage π Z)
    (r₁ : Route f' k)
    (e : AgreeOn (f ≫ π) (f' ≫ π) (((Route.blow b).exceptionalProduct h).pull f * G)) :
    AgreeOn f f' G := by
  intro z hz
  have he := e z (by rw [FiniteIdeal.support_mul]; exact Or.inr hz)
  rw [FiniteIdeal.mul_at] at he
  exact he.blow h b r₁ (le_maximalIdeal (G.ideal.mem_support.mp hz))

theorem AgreeOn.control (h : IsComplexManifold R) (b : Stage π Z)
    (r₁ : Route f' k) (a : AlongCenter A.ideal Z 1)
    (e : AgreeOn (f ≫ π) (f' ≫ π) (A.pull (f ≫ π))) :
    AgreeOn f f' ((A.up b a).pull f) := by
  have u : (Route.blow b).Follow A 1 (A.up b a) := ⟨a,rfl⟩
  rw [FiniteIdeal.pull_comp,u.total h,pow_one,FiniteIdeal.pull_mul] at e
  exact e.divide_exceptional h b r₁

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
