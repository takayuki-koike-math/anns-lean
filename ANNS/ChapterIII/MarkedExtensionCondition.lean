module

public import ANNS.ChapterIII.MarkedExtensionSelected

/-! # ANNS III.2.71–72. Stability hypotheses needed for induction on the number of older components. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

/-- A condition on a marked ideal and an initial boundary. -/
abbrev MarkedCondition := (R : LocRingSpC) → Set R.space → FiniteIdeal R → ℕ → Prop

/-- Only open restrictions and admissible blowups preserving the given
boundary enter in the induction on additional labels. -/
structure Preserved (Φ : MarkedCondition) : Prop where
  restrict : ∀ {R T : LocRingSpC} {Z : Set R.space} {A : FiniteIdeal R} {n : ℕ},
    Φ R Z A n → Labelled R Z → ∀ (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      Φ T (i.val.base ⁻¹' Z) (A.pull i) n
  transform : ∀ {R T : LocRingSpC} {Z W : Set R.space} {A : FiniteIdeal R}
    {n : ℕ} {π : T ⟶ R}, Φ R Z A n → Labelled R Z →
    ∀ (b : Stage π W) (a : AlongCenter A.ideal W n), Respects R Z W →
      Φ T (π.val.base ⁻¹' (Z ∪ W)) (A.up b a) n

/-- Resolve every instance of the condition, in the presence of k older labels. -/
def SolvesWith (Φ : MarkedCondition) (δ : Dimension.Value) (k : ℕ) : Prop :=
  ∀ {R : LocRingSpC} {Y Z K : Set R.space} {A : FiniteIdeal R} {n : ℕ},
    BoundaryExtension R Y k Z → Φ R Y A n → (∀ x, localDim R x ≤ δ) →
    IsCompact K → 0 < n → AdaptedResolution Z A n K

theorem SolvesWith.zero {Φ : MarkedCondition}
    (w : ∀ {R : LocRingSpC} {Y K : Set R.space} {A : FiniteIdeal R} {n : ℕ},
      Labelled R Y → Φ R Y A n → (∀ x, localDim R x ≤ δ) →
        IsCompact K → 0 < n → AdaptedResolution Y A n K) : SolvesWith Φ δ 0 := by
  intro R Y Z K A n v p hd hc hn
  obtain rfl := v.zero
  exact w v.inner p hd hc hn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
