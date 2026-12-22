module

public import ANNS.ChapterIII.MarkedTransportAgreement

/-! # ANNS III.2.71–72. Transport of the homogenized ideal near a common image point. -/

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

theorem FiniteIdeal.equal_near (e : A.atPoint x = B.atPoint x) :
    ∀ᶠ z in 𝓝 x, A.atPoint z = B.atPoint z :=
  StalkComparison.eq_near _ _ (A.ideal.finite_iff.mp A.finite x)
    (B.ideal.finite_iff.mp B.finite x) e

theorem FiniteIdeal.equal_restrict (e : A.atPoint x = B.atPoint x) :
    ∃ U : Opens R.space, x ∈ U ∧ A.pull (inclusion R U) = B.pull (inclusion R U) := by
  obtain ⟨V,s,hv,hx⟩ := mem_nhds_iff.mp (FiniteIdeal.equal_near e)
  refine ⟨⟨V,hv⟩,hx,FiniteIdeal.ext fun z => ?_⟩
  rw [FiniteIdeal.pull_at,FiniteIdeal.pull_at]
  exact congrArg (Ideal.map _) (s z.property)

variable [LocallyRingedSpace.IsOpenImmersion φ.val]
    [LocallyRingedSpace.IsOpenImmersion ψ.val]

theorem CongruentAt.homogenize (A : FiniteIdeal R) (h : IsComplexManifold R) (n : ℕ)
    (e : CongruentAt φ ψ y ((A.derived h n).pull ψ |>.atPoint y)) :
    ((A.homogenize h n).pull φ).atPoint y = ((A.homogenize h n).pull ψ).atPoint y := by
  let _ := ((corollary_2_5 (OpenRestriction.manifold ψ h)).2 y).1
  rw [← pointMap_ideal φ y e.point (A.homogenize h n),
    ← pointMap_ideal ψ y rfl (A.homogenize h n)]
  apply A.homogenize_map h n _ _ _ (pointMap_bijective φ y e.point).surjective
    (pointMap_bijective ψ y rfl)
  · intro z
    rw [pointMap_constant,pointMap_constant]
  · intro z
    rw [pointMap_ideal]
    exact e.diff e.point rfl z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
