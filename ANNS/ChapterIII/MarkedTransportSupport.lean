module

public import ANNS.ChapterIII.MarkedTransportHomogeneous

/-! # ANNS III.2.71–72. The support of the homogenized ideal and comparison over its full cosupport. -/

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

namespace FiniteIdeal

theorem derived_support (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.derived g n).ideal.support = locus A.ideal (n+1) :=
  (locus_eq g A.finite n).symm

theorem homogenize_support (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ) :
    (A.homogenize g n).ideal.support = locus A.ideal (n+1) := by
  apply le_antisymm
  · have e := loci (A.last_power_le_homogenize g n) 1
    rw [locus_one,locus_one] at e
    exact e.trans ((support_pow_sub _ _).trans (derived_support _ g _).le)
  · rw [← Equivalent.loci (A.homogenize_equiv g n),← locus_one]
    exact locus_anti _ (Nat.succ_pos _)

theorem homogenize_pull (A : FiniteIdeal R) (g : IsComplexManifold R) (n : ℕ)
    [LocallyRingedSpace.IsOpenImmersion φ.val]
    [LocallyRingedSpace.IsOpenImmersion ψ.val]
    (same : φ.val.base ⁻¹' locus A.ideal (n+1) = ψ.val.base ⁻¹' locus A.ideal (n+1))
    (u : ∀ y, ψ.val.base y ∈ locus A.ideal (n+1) →
      CongruentAt φ ψ y (((A.derived g n).pull ψ).atPoint y)) :
    (A.homogenize g n).pull φ = (A.homogenize g n).pull ψ := by
  apply ext
  intro y
  by_cases hy : ψ.val.base y ∈ locus A.ideal (n+1)
  · exact (u y hy).homogenize A g n
  exact (((A.homogenize g n).pull φ).ideal.off_support (x := y) (by rw [support_pull,homogenize_support,same]; exact hy)).trans
    (((A.homogenize g n).pull ψ).ideal.off_support (x := y) (by rw [support_pull,homogenize_support]; exact hy)).symm

end FiniteIdeal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
