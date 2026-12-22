module

public import ANNS.ChapterIII.MarkedFixedExtensionStage

/-! # ANNS III.2.71–72. A boundary with a finite list of additional invariant labels. -/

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

inductive FixedExtension (Γ : Comparisons R) (Y : Set R.space) :
    ℕ → Set R.space → Prop
  | base (u : FixedBoundary Γ Y) : FixedExtension Γ Y 0 Y
  | add {W Z : Set R.space} {k : ℕ} (v : FixedLabel Γ W Z)
      (t : FixedExtension Γ Y k Z) : FixedExtension Γ Y (k+1) (W ∪ Z)

namespace FixedExtension

variable (v : FixedExtension Γ Y₁ k Z)
include v

theorem geometry : BoundaryExtension R Y₁ k Z := by
  induction v with
  | base u => exact .base u.labelled
  | add t _ ih => exact .add t.geometry ih

theorem inner : FixedBoundary Γ Y₁ := by
  induction v with
  | base u => exact u
  | add _ _ ih => exact ih

theorem outer : FixedBoundary Γ Z := by
  cases v with
  | base u => exact u
  | add b _ => exact b.together

theorem pull (g : Γ.Generated) (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    FixedExtension (Γ.carry i) (i.val.base ⁻¹' Y₁) k (i.val.base ⁻¹' Z) := by
  induction v with
  | base u => exact .base (u.pull g i)
  | add b _ ih => exact .add (b.pull g i) ih

theorem next (g : Γ.Generated) (b : Stage π Z₀) (p : Γ.Fixed Z₀) (w : Respects R Z Z₀) :
    FixedExtension (Γ.carry π) (π.val.base ⁻¹' (Y₁ ∪ Z₀)) k (π.val.base ⁻¹' (Z ∪ Z₀)) := by
  induction v with
  | base u => exact .base (u.next g b w p)
  | add h _ ih =>
    rw [← h.geometry.total]
    exact .add (h.next g b p w) (ih (Respects.mono w subset_union_right))

end FixedExtension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
