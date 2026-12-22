module

public import ANNS.ChapterIII.MarkedContactSurfaceFlag

/-! # ANNS III.2.71–72. Log resolution for a subscheme lying in a smooth surface cut out by a flag. -/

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

theorem SmoothFlag.adapted_cuts (v : SmoothFlag F) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ ↑(2+F.length)) (e : F ≠ [])
    (A : FiniteIdeal R) (hc : IsCompact K) (hn : 0 < n) :
    AdaptedResolution ∅ (A.cuts n F) n K :=
  v.adapted_powers g hd e (FiniteIdeal.cuts_contains A n) hc hn

theorem SmoothFlag.subscheme_log (v : SmoothFlag F) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ ↑(2+F.length)) (e : F ≠ [])
    (h : ∀ M ∈ F, M ≤ A) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U), LogResolution (Resolution.restrict A.ideal U) π :=
  (v.adapted_powers g hd e (A := A) (fun M u => by rw [pow_one]; exact h M u)
    hc Nat.one_pos).log g

theorem flag_surface_2_71 (g : IsComplexManifold R) (hi : I.IsCoherent)
    (v : SmoothFlag F) (e : F ≠ []) (hd : ∀ x, localDim R x ≤ ↑(2+F.length))
    (h : ∀ M ∈ F, ∀ x, M.atPoint x ≤ I.atPoint x) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! E : Cartier.Divisor T,
          (∃ he : Effective E, extendIdeal π (Resolution.restrict I U) = Twist.ideal he) ∧
          HasSNC (toWeil a.smooth E) := by
  let A : FiniteIdeal R := ⟨I,hi.1⟩
  obtain ⟨U,hU,T,π,a⟩ := v.subscheme_log (A := A) g hd e h hc
  exact ⟨U,hU,T,π,a,a.formula_168⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
