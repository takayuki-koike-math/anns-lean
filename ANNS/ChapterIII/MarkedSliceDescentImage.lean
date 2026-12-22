module

public import ANNS.ChapterIII.MarkedSliceDescentOverlap

/-! # ANNS III.2.71–72. Ambient image of a center and comparison on its cosupport. -/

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

/-- The image on the ambient space of a subset selected in one lower chart. -/
def centerImage (M : FiniteIdeal R) (i : M.ideal.object ⟶ S) (W : Set S.space) : Set R.space :=
  M.ideal.inclusionMap.val.base '' (i.val.base ⁻¹' W)

theorem centerImage_mem {f : M.ideal.object ⟶ S} (e : M.ideal.inclusionMap.val.base u = x) :
    x ∈ centerImage M f W ↔ f.val.base u ∈ W := by
  rw [← e]
  exact Set.ext_iff.mp (inside_preimage M (f.val.base ⁻¹' W)) u

theorem centerImage_eq {f : M.ideal.object ⟶ S} {g : H₁.ideal.object ⟶ S}
    (a : centerImage M f W ⊆ Z) (b : centerImage H₁ g W ⊆ Z)
    (i : Z ⊆ M.ideal.support) (j : Z ⊆ H₁.ideal.support)
    (e : ∀ {x} (_ : x ∈ Z) {u : M.ideal.object.space} {v : H₁.ideal.object.space},
      M.ideal.inclusionMap.val.base u = x → H₁.ideal.inclusionMap.val.base v = x →
        (f.val.base u ∈ W ↔ g.val.base v ∈ W)) :
    centerImage M f W = centerImage H₁ g W := by
  ext x
  by_cases hx : x ∈ Z
  · have t := i hx
    have t' := j hx
    rw [← M.ideal.inclusion_range] at t
    rw [← H₁.ideal.inclusion_range] at t'
    obtain ⟨u,hu⟩ := t
    obtain ⟨v,hv⟩ := t'
    rw [centerImage_mem hu,centerImage_mem hv]
    exact e hx hu hv
  exact iff_of_false (fun h => hx (a h)) (fun h => hx (b h))

theorem CoefficientTransform.image_center {f : M.ideal.object ⟶ S}
    [LocallyRingedSpace.IsOpenImmersion f.val] (u : CoefficientTransform A n M C)
    (e : C.pull M.ideal.inclusionMap = P.pull f)
    (w : W ⊆ locus P.ideal (factorial (n+1))) :
    centerImage M f W ⊆ locus A.ideal (n+1) := by
  apply image_subset_iff.mpr
  rw [← u.trace,e,FiniteIdeal.locus_pull]
  exact preimage_mono w

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
