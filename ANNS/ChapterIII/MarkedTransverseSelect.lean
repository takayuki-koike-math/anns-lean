module

public import ANNS.ChapterIII.MarkedTransverseAway

/-! # ANNS III.2.71–72. Choose one older component, leaving any finite subset of the other labels. -/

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

def attachIndex (p : ι) (F : Finset ι) (h : p ∉ F) : Option F ↪ ι where
  toFun
    | none => p
    | some i => i.val
  inj' := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact (h ((show p = j.val from e).symm ▸ j.property)).elim
    · exact (h ((show i.val = p from e) ▸ i.property)).elim
    exact congrArg some (Subtype.ext e)

theorem selected_subtype (ℱ : ι → Set R.space) (F : Finset ι) :
    selected (fun i : F => ℱ i.val) Finset.univ = selected ℱ F := by
  ext x
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨i.val,i.property,h⟩
  rintro ⟨i,hi,h⟩
  exact ⟨⟨i,hi⟩,Finset.mem_univ _,h⟩

theorem selected_insert (ℱ : ι → Set R.space) (p : ι) (F : Finset ι) :
    selected ℱ (insert p F) = ℱ p ∪ selected ℱ F := by
  ext x
  constructor
  · rintro ⟨i,hi,h⟩
    rcases Finset.mem_insert.mp hi with rfl|a
    · exact Or.inl h
    exact Or.inr ⟨i,a,h⟩
  rintro (hx|⟨i,hi,h⟩)
  · exact ⟨p,Finset.mem_insert_self _ _,hx⟩
  exact ⟨i,Finset.mem_insert_of_mem hi,h⟩

theorem transverse_of_label (v : Boundary ℱ) {F : Finset ι} (h : p ∉ F) :
    TransverseLabel R (ℱ p) (selected ℱ F) := by
  refine ⟨F,inferInstance,_,?_,selected_subtype ℱ F⟩
  have e : augmented (ℱ p) (fun j : F => ℱ j.val) = ℱ ∘ attachIndex p F h := by
    funext i
    cases i <;> rfl
  rw [e]
  exact v.reindex _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
