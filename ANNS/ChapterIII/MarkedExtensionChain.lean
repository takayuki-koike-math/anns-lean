module

public import ANNS.ChapterIII.MarkedTransverseJoint

/-! # ANNS III.2.71–72. Keep the number of older labels fixed under new exceptional divisors. -/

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

/-- Z consists of Y and k additional smooth labels. Only these k labels
will need to be separated from the order locus. -/
inductive BoundaryExtension (R : LocRingSpC) (Y : Set R.space) :
    ℕ → Set R.space → Prop
  | base (u : Labelled R Y) : BoundaryExtension R Y 0 Y
  | add {W Z : Set R.space} {k : ℕ} (v : TransverseLabel R W Z)
      (t : BoundaryExtension R Y k Z) : BoundaryExtension R Y (k+1) (W ∪ Z)

namespace BoundaryExtension

variable (v : BoundaryExtension R Y₁ k Z)
include v

theorem subset : Y₁ ⊆ Z := by
  induction v with
  | base => exact Subset.rfl
  | add _ _ ih => exact ih.trans subset_union_right

theorem inner : Labelled R Y₁ := by
  induction v with
  | base u => exact u
  | add _ _ ih => exact ih

theorem outer : Labelled R Z := by
  cases v with
  | base u => exact u
  | add b _ => exact b.together

theorem pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    BoundaryExtension T (i.val.base ⁻¹' Y₁) k (i.val.base ⁻¹' Z) := by
  induction v with
  | base u => exact .base (u.pull i)
  | add b _ ih => exact .add (b.pull i) ih

theorem next (b : Stage π Z₀) (w : Respects R Z Z₀) :
    BoundaryExtension T (π.val.base ⁻¹' (Y₁ ∪ Z₀)) k (π.val.base ⁻¹' (Z ∪ Z₀)) := by
  induction v with
  | base u => exact .base (u.next b w)
  | add h _ ih =>
    rw [← h.total]
    exact .add (h.next b w) (ih (Respects.mono w subset_union_right))

end BoundaryExtension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
