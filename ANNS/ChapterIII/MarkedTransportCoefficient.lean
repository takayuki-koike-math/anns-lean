module

public import ANNS.ChapterIII.MarkedTransportSupport

/-! # ANNS III.2.71–72. Simultaneous comparison of the last derivative, homogenization and coefficient ideals. -/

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
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}

variable [LocallyRingedSpace.IsOpenImmersion φ.val]
    [LocallyRingedSpace.IsOpenImmersion ψ.val]

theorem FiniteIdeal.transport_data (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ)
    (e : (A.homogenize g n).pull φ = (A.homogenize g n).pull ψ) :
    (A.derived g n).pull φ = (A.derived g n).pull ψ ∧
    ((A.homogenize g n).coefficient g n).pull φ =
      ((A.homogenize g n).coefficient g n).pull ψ := by
  constructor
  · rw [← A.homogenize_last g n,derived_open,derived_open,e]
  · rw [coefficient_open,coefficient_open,e]

theorem CongruentAt.near (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ)
    (e : CongruentAt φ ψ y (((A.derived g n).pull ψ).atPoint y)) :
    ∃ U : Opens T.space, y ∈ U ∧
      (A.homogenize g n).pull (inclusion T U ≫ φ) =
        (A.homogenize g n).pull (inclusion T U ≫ ψ) ∧
      (A.derived g n).pull (inclusion T U ≫ φ) =
        (A.derived g n).pull (inclusion T U ≫ ψ) ∧
      ((A.homogenize g n).coefficient g n).pull (inclusion T U ≫ φ) =
        ((A.homogenize g n).coefficient g n).pull (inclusion T U ≫ ψ) := by
  obtain ⟨U,hu,hv⟩ := FiniteIdeal.equal_restrict (e.homogenize A g n)
  rw [← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp] at hv
  have : LocallyRingedSpace.IsOpenImmersion (inclusion T U ≫ φ).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion ((inclusion T U).val ≫ φ.val))
  have : LocallyRingedSpace.IsOpenImmersion (inclusion T U ≫ ψ).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion ((inclusion T U).val ≫ ψ.val))
  exact ⟨U,hu,hv,A.transport_data g n hv⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
