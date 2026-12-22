module

public import ANNS.ChapterIII.MarkedSliceDescentCenter

/-! # ANNS III.2.71–72. Direct comparison on overlaps before any blowup. -/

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
variable {c : EquationChange A C B M H₁ ℱ x}
attribute [local instance] SliceChange.lOpen SliceChange.rOpen
variable {u : M.ideal.object.space} {v : H₁.ideal.object.space} {𝒢 : ι → Set S.space}
    {𝒲 : Set L.space} {h₁ : M.ideal.object ⟶ S} {h₂ : H₁.ideal.object ⟶ S}
    {l₁ : N.ideal.object ⟶ L} {l₂ : H₂.ideal.object ⟶ L}

theorem Contact.same_initial [Finite ι] (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (i : CoefficientChart ((A.homogenize h n).coefficient h n) M ℱ P 𝒢 h₁)
    (j : CoefficientChart ((A.homogenize h n).coefficient h n) H₁ ℱ P 𝒢 h₂)
    (c : (Comparisons.matching P 𝒢).Fixed W)
    (w₀ : W ⊆ locus P.ideal (factorial (n+1))) :
    centerImage M h₁ W = centerImage H₁ h₂ W := by
  let _ := i.immersion
  let _ := j.immersion
  let idR : R ⟶ R := 𝟙 R
  let _ : LocallyRingedSpace.IsOpenImmersion idR.val := iso_open (Iso.refl R)
  have u (B : FiniteIdeal R) (k : ℕ) : (Route.chart idR).Follow B k B := B.pull_id.symm
  exact v.same_center (q := 𝟙 S) w b b' i j (u A _) (u M _) (u H₁ _) (𝟙 _) (𝟙 _)
    (by simp [idR]) (by simp [idR]) (by simp) (by simp)
    (by rw [Comparisons.carry_id]; exact c) w₀ (u _ _) i.ideal j.ideal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
