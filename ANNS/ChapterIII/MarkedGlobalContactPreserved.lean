module

public import ANNS.ChapterIII.MarkedExtensionInduction

/-! # ANNS III.2.71–72. Global contact transverse to the newly created labels is preserved. -/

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

def GlobalContact : MarkedCondition := fun R Z A n =>
  ∃ (m : ℕ) (M : FiniteIdeal R) (g : IsComplexManifold R), n = m+1 ∧
    Contact g A m M ∧ TransverseLabel R M.ideal.support Z

namespace GlobalContact

theorem empty (c : Contact g A n M) : GlobalContact R ∅ A (n+1) :=
  ⟨n,M,g,rfl,c,c.toSimpleEquation.transverse_empty g⟩

theorem preserved : Preserved GlobalContact := by
  constructor
  · rintro R T Z A n ⟨m,M,g,rfl,c,h⟩ _ i hi
    have u := h.pull i
    rw [← M.support_pull] at u
    exact ⟨m,M.pull i,_,rfl,c.restrict i,u⟩
  rintro R T Z W A n π ⟨m,M,g,rfl,c,h⟩ _ b a w
  have v := CoefficientTransform.start c
  exact ⟨m,_,_,rfl,(v.up b a).contact,h.up c.toSimpleEquation b (v.along_contact a) w⟩

theorem solve (u : AdaptedMaximal d) : SolvesWith GlobalContact ↑(d+1) 0 := by
  apply SolvesWith.zero
  rintro R Y K A n _ ⟨m,M,g,rfl,c,ι,t,D,z,rfl⟩ hd hc _
  exact ((CoefficientTransform.start c).adapted_step z u hd hc).mono Subset.rfl subset_union_right

end GlobalContact

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
