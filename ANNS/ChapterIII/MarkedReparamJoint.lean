module

public import ANNS.ChapterIII.MarkedReparamIdeals

/-! # ANNS III.2.71–72. Transport of several ideals on one neighborhood of the common center. -/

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

attribute [local instance] Matching.lOpen Matching.rOpen

theorem Matching.simultaneous [Finite ι] (c : Matching s₀ t₀)
    (b : Boundary ℱ)
    (e : ∀ i : through ℱ x, ∃ j, s₀ j = t₀ j ∧
      (vanishing R (ℱ i.val)).atPoint x = Ideal.span {s₀ j})
    (u : maximalIdeal (LocalRing R x) = Ideal.span (range s₀))
    (A : FiniteIdeal R) (m : ℕ) (w : ∀ j, t₀ j - s₀ j ∈ (A.derived b.manifold m).atPoint x)
    (i : Fin (n+1)) (p : M.atPoint x = Ideal.span {s₀ i})
    (q : H₁.atPoint x = Ideal.span {t₀ i}) :
    ∀ᶠ z in 𝓝 c.center,
      ((A.homogenize b.manifold m).pull c.left).atPoint z =
        ((A.homogenize b.manifold m).pull c.right).atPoint z ∧
      (M.pull c.left).atPoint z = (H₁.pull c.right).atPoint z ∧
      ∀ l, ((Labels.idealOf b l).pull c.left).atPoint z =
        ((Labels.idealOf b l).pull c.right).atPoint z :=
  (FiniteIdeal.equal_near ((c.congruent b.manifold u _ w).homogenize A b.manifold m)).and
    ((FiniteIdeal.equal_near (c.principal _ _ i p q)).and
      (eventually_all.mpr fun l => FiniteIdeal.equal_near (c.labels b e l)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
