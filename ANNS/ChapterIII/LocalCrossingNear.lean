module

public import ANNS.ChapterIII.LocalCrossingDomain

/-! # ANNS III.2.71–72. A finite resolution near a set using presentations only at its singular points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

open Dimension
open scoped ENat

def boundedPart (h : IsComplexSpace R) (hr : Reduced R) (n : ℕ) : Opens R.space where
  carrier := (goodPart R : Set R.space) ∩ {x | Depth.count R x ≤ n}
  is_open' := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,he⟩
    filter_upwards [(goodPart R).isOpen.mem_nhds hx,LocalPresentation.upper hx h hr] with y hy hb
    exact ⟨hy,hb.trans he⟩

theorem bound_on_part (h : IsComplexSpace R) (hr : Reduced R) (n : ℕ) :
    Desingularizes (R.restrict (boundedPart h hr (n+1))) n := by
  let V := boundedPart h hr (n+1)
  let i := inclusion R V
  have g : NC (R.restrict V) := (on_open h hr V).mpr fun _ hx => hx.1
  refine g.bound (space_out i h) (ReducedFunctions.reduced_open i hr) ?_
  intro y
  rw [← count_open i h (space_out i h)]
  exact (show V from y).property.2

theorem in_good {K : Set R.space} (g : ∀ x ∈ K ∩ singular R, LocalPresentation R x) :
    K ⊆ (goodPart R : Set R.space) := by
  intro x hx
  by_cases he : x ∈ regular R
  · exact presentation_regular he
  exact g x ⟨hx,he⟩

theorem resolve_near (h : IsComplexSpace R) (hr : Reduced R) {K : Set R.space}
    (g : ∀ x ∈ K ∩ singular R, LocalPresentation R x)
    (b : ∀ x ∈ K ∩ singular R, Depth.count R x ≤ n+1) :
    ∃ V : Opens R.space, K ⊆ V ∧ Desingularizes (R.restrict V) n := by
  refine ⟨boundedPart h hr (n+1),?_,bound_on_part h hr n⟩
  intro x hx
  refine ⟨in_good g hx,?_⟩
  by_cases he : x ∈ singular R
  · exact b x ⟨hx,he⟩
  obtain ⟨a,⟨p,rfl⟩⟩ := piece_of_presentation h hr (in_good g hx)
  have hn : p ∉ atLeast a.obj 2 := fun hp => he (a.singular.ge hp)
  change ¬ 2 ≤ Depth.count a.obj p at hn
  change Depth.count R (a.enter.val.base p) ≤ n+1
  rw [count_open a.enter h a.space]
  change Depth.count a.obj p ≤ n+1
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
