module

public import ANNS.ChapterIII.MarkedClosePairCorrespond

/-! # ANNS III.2.71–72. Comparisons imply equality of the two preimages of any permissible invariant center. -/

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

theorem Corresponds.agree [LocallyRingedSpace.IsOpenImmersion r₁.val]
    [LocallyRingedSpace.IsOpenImmersion r₂.val] (v : Corresponds Γ₀ h A n r₁ r₂)
    (c : Γ₀.Fixed W) (e : x ∈ locus A.ideal (n+1)) :
    r₁.val.base x ∈ W ↔ r₂.val.base x ∈ W := by
  obtain ⟨p,l⟩ := v x e
  let _ := comp_open p.left r₁
  let _ := comp_open p.right r₂
  have a := Set.ext_iff.mp (c l) p.center
  change r₁.val.base (p.left.val.base p.center) ∈ W ↔
    r₂.val.base (p.right.val.base p.center) ∈ W at a
  rwa [p.lPoint,p.rPoint] at a

theorem Corresponds.center [LocallyRingedSpace.IsOpenImmersion r₁.val]
    [LocallyRingedSpace.IsOpenImmersion r₂.val] (v : Corresponds Γ₀ h A n r₁ r₂)
    (c : Γ₀.Fixed W) (w : W ⊆ locus P.ideal (n+1))
    (a : Equivalent A (n+1) (P.pull r₁) (n+1))
    (b : Equivalent A (n+1) (P.pull r₂) (n+1)) :
    r₁.val.base ⁻¹' W = r₂.val.base ⁻¹' W := by
  ext x
  by_cases hx : x ∈ locus A.ideal (n+1)
  · exact v.agree c hx
  refine iff_of_false (fun p => hx ?_) (fun p => hx ?_)
  · rw [Equivalent.loci a,P.locus_pull]
    exact w p
  rw [Equivalent.loci b,P.locus_pull]
  exact w p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
