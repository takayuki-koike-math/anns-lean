module

public import ANNS.ChapterIII.MarkedClosePairCenter

/-! # ANNS III.2.71–72. Obtaining the local comparison directly from two choices of maximal contact. -/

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
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}

/-- The two chart maps on the same overlap need not identify their chosen
hypersurfaces. After a change close on the last differential ideal they are
related by the comparisons of the homogenized ideal and the augmented labels. -/
theorem Corresponds.contact [Finite ι] [LocallyRingedSpace.IsOpenImmersion r₁.val]
    [LocallyRingedSpace.IsOpenImmersion r₂.val] {𝒢 : ι → Set S.space}
    (v : Contact h A n (G.pull r₁)) (w : Contact h A n (G.pull r₂))
    (b : Boundary (augmented (G.pull r₁).ideal.support ℱ))
    (b' : Boundary (augmented (G.pull r₂).ideal.support ℱ))
    (a₁ : P.pull r₁ = A.homogenize h n) (a₂ : P.pull r₂ = A.homogenize h n)
    (t₁ : inverse r₁ 𝒢 = ℱ) (t₂ : inverse r₂ 𝒢 = ℱ) :
    Corresponds (Comparisons.matching P (augmented G.ideal.support 𝒢)) h A n r₁ r₂ := by
  intro x hx
  obtain ⟨c⟩ := v.change w b b' hx
  let _ := c.lOpen
  let _ := c.rOpen
  let _ := comp_open c.left r₁
  let _ := comp_open c.right r₂
  refine ⟨c.closePair,?_⟩
  change (Comparisons.matching P (augmented G.ideal.support 𝒢)).relates
    (c.left ≫ r₁) (c.right ≫ r₂)
  apply Comparisons.matching_pair
  · rw [FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,a₁,a₂,c.first]
  rw [inverse_augmented,inverse_augmented,← FiniteIdeal.support_pull,
    ← FiniteIdeal.support_pull,FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,c.equation]
  have e : inverse (c.left ≫ r₁) 𝒢 = inverse (c.right ≫ r₂) 𝒢 := by
    change inverse c.left (inverse r₁ 𝒢) = inverse c.right (inverse r₂ 𝒢)
    rw [t₁,t₂,c.labels]
  rw [e]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
