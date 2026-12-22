module

public import ANNS.ChapterIII.MarkedInvariantSurfaceDiscrete

/-! # ANNS III.2.71–72. A simultaneous invariant blowup decreases the full bound over all isolated points. -/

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
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
open Branches
variable {U₁ : Set R.space}

theorem Comparisons.Keeps.higher (u : Γ.Keeps A) (n : ℕ) :
    Γ.Fixed (Higher A n) := by
  intro S i j _ _ v
  rw [← higher_pull,← higher_pull,u v]

/-- Blow up the entire higher codimension part at once. The bound decreases
over every point of that part, with no ordering or enumeration of points. -/
theorem FullBound.drop_higher (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (z : FullRegular A n) (v : FullBound A n (K ∩ Higher A n) (k+1))
    (e : ∀ x ∈ Higher A n, locus A.ideal n =ᶠ[𝓝 x] Higher A n)
    (b : Stage π (Higher A n)) (a : AlongCenter A.ideal (Higher A n) n) :
    FullBound (A.up b a) n ((π.val.base ⁻¹' K) ∩ Higher (A.up b a) n) k := by
  apply points.mpr
  intro y hy
  have hx : π.val.base y ∈ Higher A n := by
    by_contra u
    exact u ((higher_away b a u).mp hy.2)
  have t := (points (k := k+1) (A := A) (n := n) (K := K ∩ Higher A n)).mp v
  exact points.mp (step_at g hd hn z (t _ ⟨hy.1,hx⟩) b a (e _ hx)) y rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
