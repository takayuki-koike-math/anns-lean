module

public import ANNS.ChapterIII.MonomialExchangeStage
public import ANNS.ChapterIII.MarkedFlagSeparate

/-! # ANNS III.2.71–72. A single distinguished smooth hypersurface transverse to a labelled divisor. -/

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

/-- W can be added as a separate label to a presentation of Z. -/
def TransverseLabel (R : LocRingSpC) (W Z : Set R.space) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (D : ι → Set R.space),
    Boundary (augmented W D) ∧ selected D Finset.univ = Z

namespace TransverseLabel

variable (v : TransverseLabel R W₀ Z)
include v

theorem labelled : Labelled R Z := by
  obtain ⟨ι,a,F,b,rfl⟩ := v
  exact ⟨ι,a,F,b.forget,rfl⟩

theorem together : Labelled R (W₀ ∪ Z) := by
  obtain ⟨ι,a,F,b,rfl⟩ := v
  exact ⟨_,inferInstance,_,b,selected_augmented W₀ F⟩

theorem equation : ∃ M : FiniteIdeal R, SimpleEquation M ∧ M.ideal.support = W₀ := by
  obtain ⟨ι,a,F,b,_⟩ := v
  exact ⟨Labels.idealOf b none,Labels.simple b none,Labels.support b none⟩

theorem closed : IsClosed W₀ := by
  obtain ⟨ι,a,F,b,_⟩ := v
  exact b.closed none

theorem pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    TransverseLabel T (i.val.base ⁻¹' W₀) (i.val.base ⁻¹' Z) := by
  obtain ⟨ι,a,F,b,rfl⟩ := v
  have h := b.restrict i
  rw [inverse_augmented] at h
  exact ⟨ι,a,_,h,selected_inverse _ _ _⟩

end TransverseLabel

theorem SimpleEquation.transverse_empty (w : SimpleEquation M) (g : IsComplexManifold R) :
    TransverseLabel R M.ideal.support ∅ := by
  refine ⟨Empty,inferInstance,_,w.as_boundary g,?_⟩
  ext x
  simp [selected]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
