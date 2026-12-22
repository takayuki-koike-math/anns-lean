module

public import ANNS.ChapterIII.MarkedContactSurfaceResolution

/-! # ANNS III.2.71–72. For reduced analytic sets, ordinary set containment suffices. -/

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

theorem reduced_subscheme_of_subset (g : IsComplexManifold R)
    (w : SimpleEquation M) (e : vanishing R I.support = I) (v : I.support ⊆ M.ideal.support) :
    ∀ x, M.atPoint x ≤ I.atPoint x := by
  intro x
  change M.ideal.atPoint x ≤ I.atPoint x
  rw [← w.reduced g]
  exact le_trans (vanishing_le (R := R) (B := I.support) (Eventually.of_forall fun _ h => v h))
    (le_of_eq (congrArg (fun J : DefiningIdeal R => J.atPoint x) e))

theorem flag_reduced_2_71 (g : IsComplexManifold R) (hi : I.IsCoherent)
    (v : SmoothFlag F) (e : F ≠ []) (hd : ∀ x, localDim R x ≤ ↑(2+F.length))
    (h : ∀ M ∈ F, SimpleEquation M) (a : vanishing R I.support = I)
    (w : I.support ⊆ meetSet F) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  flag_surface_2_71 g hi v e hd (fun M t =>
    reduced_subscheme_of_subset g (h M t) a (fun _ hx => w hx M t)) hc

theorem hypersurface_reduced_2_71 (g : IsComplexManifold R) (hi : I.IsCoherent)
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K)
    (w : SimpleEquation M) (a : vanishing R I.support = I) (e : I.support ⊆ M.ideal.support) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) :=
  hypersurface_2_71 g hi hd hc w (reduced_subscheme_of_subset g w a e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
