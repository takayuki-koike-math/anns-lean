module

public import ANNS.ChapterIII.MarkedLinkStep
public import ANNS.ChapterIII.MarkedExtensionInduction

/-! # ANNS III.2.71–72. One comparison-invariant old boundary component. -/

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
variable {Y₀ : Set R.space}

/-- The additional label and a compatible individual labelling of the rest
of the boundary are preserved by the comparisons. -/
def FixedLabel (Γ : Comparisons R) (W Z : Set R.space) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (D : ι → Set R.space),
    Boundary (augmented W D) ∧ Γ.Fixed W ∧ Γ.Labels D ∧ selected D Finset.univ = Z

namespace FixedLabel

variable (v : FixedLabel Γ W₀ Z)
include v

theorem geometry : TransverseLabel R W₀ Z := by
  obtain ⟨ι,a,F,b,_,_,e⟩ := v
  exact ⟨ι,a,F,b,e⟩

theorem fixed : Γ.Fixed W₀ := by
  obtain ⟨_,_,_,_,t,_⟩ := v
  exact t

theorem together : FixedBoundary Γ (W₀ ∪ Z) := by
  obtain ⟨ι,a,F,b,p,t,rfl⟩ := v
  refine ⟨Option ι,inferInstance,_,b,?_,selected_augmented W₀ F⟩
  rintro (_|i)
  · exact p
  · exact t i

theorem equation : ∃ M : FiniteIdeal R,
    SimpleEquation M ∧ Γ.Keeps M ∧ M.ideal.support = W₀ := by
  obtain ⟨M,t,e⟩ := v.geometry.equation
  refine ⟨M,t,Comparisons.Keeps.of_support ?_ v.geometry.labelled.simple.1.1.1 t,e⟩
  rw [e]
  exact v.fixed

theorem pull (g : Γ.Generated) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    FixedLabel (Γ.carry i) (i.val.base ⁻¹' W₀) (i.val.base ⁻¹' Z) := by
  obtain ⟨ι,a,F,b,p,t,rfl⟩ := v
  have h := b.restrict i
  rw [inverse_augmented] at h
  exact ⟨ι,a,_,h,p.carry g (.chart i),t.pull g (.chart i),selected_inverse _ _ _⟩

end FixedLabel

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
