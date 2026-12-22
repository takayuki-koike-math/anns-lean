module

public import ANNS.ChapterIII.MonomialSliceEquation

/-! # ANNS III.2.71–72. Removing a zero parameter from a generating set of a quotient local ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

theorem omit_position {α : Type} (l : α ↪ Fin (n+1)) (i : Fin (n+1))
    (h : ∀ a, l a ≠ i) :
    ∃ e : α ↪ Fin n, ∀ a, i.succAbove (e a) = l a := by
  choose g hg using fun a => Fin.exists_succAbove_eq (h a)
  refine ⟨⟨g,?_⟩,hg⟩
  intro a b e
  apply l.injective
  rw [← hg,← hg,e]

theorem omit_generator {O O' : Type} [CommRing O] [CommRing O']
    [IsLocalRing O] [IsLocalRing O'] (f : O →+* O') (v : Function.Surjective f)
    (s : Fin (n+1) → O) (hs : maximalIdeal O = Ideal.span (range s))
    (i : Fin (n+1)) (e : f (s i) = 0) :
    maximalIdeal O' = Ideal.span (range fun l => f (s (i.succAbove l))) := by
  rw [← map_maximalIdeal_of_surjective f v,hs,Ideal.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · rw [h,Function.comp_apply,e]
      exact Ideal.zero_mem _
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    exact Ideal.subset_span ⟨l,rfl⟩
  apply Ideal.span_mono
  rintro _ ⟨l,rfl⟩
  exact ⟨i.succAbove l,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
