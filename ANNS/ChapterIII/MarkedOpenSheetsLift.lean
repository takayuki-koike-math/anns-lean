module

public import ANNS.ChapterIII.MarkedOpenSheetsCenter

/-! # ANNS III.2.71–72. Universal lift and the comparison square for every local sheet. -/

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
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
open Reduction
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}
variable {c : T ⟶ R} {P₀ : Set T.space}
open Monomial.Separation
variable {q₁ : S ⟶ L} {θ : O ⟶ O₁} {y₁ y₂ : T.space} {z₁ z₂ : S.space}
    {o : L.space}

namespace OpenSheets

/-- A lift to the blow-ups over a descended center. -/
structure Lift (π : T ⟶ R) (l : L ⟶ R) (ρ : S ⟶ T) (Z : Set R.space)
    (q : S ⟶ L) : Prop where
  cover : OpenSheets π
  base : Stage l Z
  top : Stage ρ (π.val.base ⁻¹' Z)
  comm : q ≫ l = ρ ≫ π

theorem lift (w : OpenSheets π) (b : Stage l Z) (t : Stage ρ (π.val.base ⁻¹' Z)) :
    ∃ q : S ⟶ L, Lift π l ρ Z q := by
  have h : Modules.Invertible (extendIdeal (ρ ≫ π) (vanishing R Z)).asModule := by
    rw [extend_comp,w.ideal]
    exact (RegularCenter.universal t).invertible
  obtain ⟨q,e,_⟩ := (RegularCenter.universal b).universal (ρ ≫ π) t.over.source h
  exact ⟨q,w,b,t,e⟩

theorem Lift.square (v : Lift π l ρ Z q₁)
    [LocallyRingedSpace.IsOpenImmersion ξ.val]
    [LocallyRingedSpace.IsOpenImmersion (ξ ≫ π).val]
    (u : Square ξ η ρ) :
    ∃ s : Square (ξ ≫ π) η l, u.lift ≫ q₁ = s.lift := by
  have a := stage_pull u v.top
  have e : ξ.val.base ⁻¹' (π.val.base ⁻¹' Z) = (ξ ≫ π).val.base ⁻¹' Z := rfl
  obtain ⟨s⟩ := stage_other v.base a e
  have h : Modules.Invertible (extendIdeal (s.lift ≫ l) (vanishing R Z)).asModule := by
    rw [extend_comp]
    exact invertible_pull _ (RegularCenter.universal v.base).invertible
  refine ⟨s,((RegularCenter.universal v.base).universal _ a.over.source h).unique ?_ rfl⟩
  rw [Category.assoc,v.comm,← Category.assoc,u.comm,Category.assoc,s.comm]

end OpenSheets

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
