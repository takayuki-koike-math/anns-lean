module

public import ANNS.ChapterIII.MarkedAdaptedMaximal

/-! # ANNS III.2.71–72. Adapted maximal order as a sufficient induction target in all dimensions. -/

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

theorem adapted_iff (δ : Dimension.Value) :
    AdaptedMaximal δ ↔ ∀ {R : LocRingSpC} {Z : Set R.space} {A : FiniteIdeal R}
      {n : ℕ} {K : Set R.space}, Simple R Z → (∀ x, localDim R x ≤ δ) →
      IsCompact K → 0 < n → (∀ x ∈ K, A.atPoint x ≠ ⊥) → AdaptedResolution Z A n K := by
  constructor
  · intro w R Z A n K
    exact AdaptedMaximal.marked w
  intro w R Z A n K z hd hc hn a
  exact w z.simple hd hc hn fun x _ =>
    stalk_ne_bot (a.dense z.simple.1.1.1 A.finite) (A.ideal.finite_iff.mp A.finite x)

theorem AdaptedMaximal.all_dimensions (w : ∀ d : ℕ, AdaptedMaximal d) : AdaptedMaximal ⊤ := by
  intro R Z A n K z _ hc hn a
  obtain ⟨d,U,hU,hd⟩ := Threshold.compact_dimension z.simple.1.1.1 hc
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  exact .shrink i e (w d (z.pull i) hd (compact_preimage_open i e hc) hn (a.pull i))

theorem AdaptedMaximal.theorem_2_71 (w : AdaptedMaximal δ) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ δ) (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  CleanMaximal.theorem_2_71 (AdaptedMaximal.simple w) g hd hi hn hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
