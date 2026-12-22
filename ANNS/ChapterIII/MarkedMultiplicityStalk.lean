module

public import ANNS.ChapterIII.MarkedMultiplicityEquiv

/-! # ANNS III.2.71–72. The monomial stalk depends just on the local branches and their exponents. -/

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
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold

theorem branch_prod [Fintype ι] (b : Boundary ℱ) (u : ι → ℕ) (x : R.space)
    [Fintype (through ℱ x)] :
    (Threshold.single b u).atPoint x =
      ∏ i : through ℱ x, branch ℱ x i.val ^ u i.val := by
  rw [Threshold.stalk,term]
  have h : ∀ i, i ∈ active ℱ x ↔ i ∈ through ℱ x := fun i => Set.ext_iff.mp (active_eq ℱ x) i
  refine Eq.trans ?_ (Finset.prod_subtype (p := fun i => i ∈ through ℱ x)
    (active ℱ x) h (fun i => branch ℱ x i ^ u i))
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [b.unit_iff.mpr (mt (h i).mpr hi),← Ideal.one_eq_top,one_pow]

theorem match_stalk [Fintype ι] [Fintype σ] (b : Boundary ℱ) (d : Boundary 𝒟)
    (u : ι → ℕ) (v : σ → ℕ) (f : through ℱ x ≃ through 𝒟 x)
    (a : ∀ i, ∀ᶠ y in 𝓝 x, y ∈ ℱ i.val ↔ y ∈ 𝒟 (f i).val)
    (e : ∀ i, u i.val = v (f i).val) :
    (Threshold.single b u).atPoint x = (Threshold.single d v).atPoint x := by
  rw [branch_prod,branch_prod]
  apply Fintype.prod_equiv f
  intro i
  have t : ℱ i.val =ᶠ[𝓝 x] 𝒟 (f i).val := a i
  dsimp only [branch]
  rw [vanishing_congr t,e]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
