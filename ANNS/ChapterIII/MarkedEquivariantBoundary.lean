module

public import ANNS.ChapterIII.MarkedSliceDescentInitial
public import ANNS.ChapterIII.MarkedAdaptedProduct

/-! # ANNS III.2.71–72. Finite labels preserved by the comparisons. -/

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

/-- A single finite set of boundary labels, each preserved by the comparisons. -/
def FixedBoundary (Γ : Comparisons R) (Z : Set R.space) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space),
    Boundary F ∧ Γ.Labels F ∧ selected F Finset.univ = Z

namespace FixedBoundary

theorem empty (Γ : Comparisons R) (g : IsComplexManifold R) : FixedBoundary Γ ∅ := by
  refine ⟨Empty,inferInstance,_,Monomial.empty_boundary g,fun i => i.elim,?_⟩
  ext x
  simp [selected]

theorem labelled (z : FixedBoundary Γ Z) : Labelled R Z := by
  obtain ⟨ι,h,ℱ,v,_,rfl⟩ := z
  exact ⟨ι,h,ℱ,v,rfl⟩

theorem pull (z : FixedBoundary Γ Z) (e : Γ.Generated) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    FixedBoundary (Γ.carry i) (i.val.base ⁻¹' Z) := by
  obtain ⟨ι,h,ℱ,v,c,rfl⟩ := z
  exact ⟨ι,h,_,v.restrict i,c.pull e (.chart i),selected_inverse i ℱ _⟩

theorem next (z : FixedBoundary Γ Z₀) (e : Γ.Generated) (b : Stage π Z)
    (v : Respects R Z₀ Z) (a : Γ.Fixed Z) :
    FixedBoundary (Γ.carry π) (π.val.base ⁻¹' (Z₀ ∪ Z)) := by
  obtain ⟨ι,h,ℱ,c,p,rfl⟩ := z
  exact ⟨Option ι,inferInstance,_,c.adapted (v c Subset.rfl) b,p.after_blow e b a,c.selected_after π Z⟩

end FixedBoundary

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
