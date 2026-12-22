module

public import ANNS.ChapterIII.MarkedAdaptedClean

/-! # ANNS III.2.71–72. Carrying a finite presentation of the boundary through an adapted sequence. -/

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

/-- A single finite choice of labels for the whole boundary. -/
def Labelled (R : LocRingSpC) (Z : Set R.space) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : ι → Set R.space),
    Boundary F ∧ selected F Finset.univ = Z

namespace Labelled

theorem empty (g : IsComplexManifold R) : Labelled R ∅ := by
  refine ⟨Empty,inferInstance,_,Monomial.empty_boundary g,?_⟩
  ext x
  simp [selected]

theorem simple (z : Labelled R Z) : Simple R Z := by
  obtain ⟨ι,h,ℱ,v,rfl⟩ := z
  exact v.simple _

theorem pull (z : Labelled R Z) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : Labelled T (i.val.base ⁻¹' Z) := by
  obtain ⟨ι,h,ℱ,v,rfl⟩ := z
  exact ⟨ι,h,_,v.restrict i,selected_inverse i ℱ _⟩

theorem next (z : Labelled R Z₀) (b : Stage π Z) (v : Respects R Z₀ Z) :
    Labelled T (π.val.base ⁻¹' (Z₀ ∪ Z)) := by
  obtain ⟨ι,h,ℱ,c,rfl⟩ := z
  exact ⟨Option ι,inferInstance,_,c.adapted (v c Subset.rfl) b,c.selected_after π Z⟩

theorem realize (z : Labelled R Z) (u : AdaptedResolution Z A n K) :
    CleanNear z.simple.1.1.1 Z A n K := by
  obtain ⟨ι,h,ℱ,c,rfl⟩ := z
  exact u.labelled c Subset.rfl

theorem near (b : Simple R Z) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧ Labelled (R.restrict U) ((inclusion R U).val.base ⁻¹' Z) := by
  obtain ⟨U,ι,h,ℱ,c,hU,e,_⟩ := Divisorial.simultaneous b hc
  exact ⟨U,hU,ι,h,ℱ,c,e⟩

end Labelled

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
