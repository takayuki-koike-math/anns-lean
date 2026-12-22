module

public import ANNS.ChapterIII.MarkedInvariantMarkCurve
public import ANNS.ChapterIII.MarkedHypersurfaceSequence

/-! # ANNS III.2.71–72. Restricting a comparison and pulling back the image of a center. -/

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
variable {u : ι → ℕ} {E₀ : Faces ι}
variable {f₀ : M.ideal.object ⟶ S} {f₁ : N.ideal.object ⟶ L}
    {a : N.ideal.object ⟶ M.ideal.object}
    {l₁ l₂ : G.ideal.object ⟶ M.ideal.object} {Δ₀ : Comparisons L}

/-- The two sides of an open comparison preserving M can be restricted
with a common source to the space it defines. -/
theorem common_slices [LocallyRingedSpace.IsOpenImmersion i₁.val]
    [LocallyRingedSpace.IsOpenImmersion i₂.val] (e : M.pull i₁ = M.pull i₂) :
    ∃ l r : (M.pull i₁).ideal.object ⟶ M.ideal.object,
      LocallyRingedSpace.IsOpenImmersion l.val ∧ LocallyRingedSpace.IsOpenImmersion r.val ∧
      l ≫ M.ideal.inclusionMap = (M.pull i₁).ideal.inclusionMap ≫ i₁ ∧
      r ≫ M.ideal.inclusionMap = (M.pull i₁).ideal.inclusionMap ≫ i₂ := by
  obtain ⟨l,hl,v⟩ := open_slice M.ideal i₁
  obtain ⟨r,hr,w⟩ := open_slice_of_eq M i₂ e
  exact ⟨l,r,hl,hr,v,w⟩

theorem centerImage_preimage {f : M.ideal.object ⟶ L} {U : Set L.space}
    (v : G = M.pull i₁) (e : l₁ ≫ M.ideal.inclusionMap = G.ideal.inclusionMap ≫ i₁) :
    i₁.val.base ⁻¹' centerImage M f U = centerImage G (l₁ ≫ f) U := by
  ext z
  by_cases h : z ∈ G.ideal.support
  · let o : G.ideal.object.space := ⟨z,h⟩
    have t : M.ideal.inclusionMap.val.base (l₁.val.base o) = i₁.val.base z := map_comp _ _ e o
    rw [mem_preimage,centerImage_mem t,centerImage_mem (show G.ideal.inclusionMap.val.base o = z from rfl)]
    rfl
  · refine iff_of_false (fun ht => h ?_) (fun ht => h (inside_ambient G _ ht))
    rw [v,FiniteIdeal.support_pull]
    exact inside_ambient M _ ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
