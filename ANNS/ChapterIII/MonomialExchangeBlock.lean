module

public import ANNS.ChapterIII.MonomialExchangeNormal

/-! # ANNS III.2.71–72. Replace a normal parameter without changing the center or maximal ideal. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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

open SurfaceDescent
variable {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    {J : Ideal O} {V : Set M.ideal.object.space}


open Dimension Along
variable {α : Type} {z : O} {l : α ↪ Fin d} {s : Fin d → O}

omit [IsLocalRing O] in
theorem exchange_span (s : Fin d → O) (p : Fin d) (hz : z ∈ Ideal.span (range s))
    (solve : ∀ I : Ideal O, z ∈ I → (∀ i, i ≠ p → s i ∈ I) → s p ∈ I) :
    Ideal.span (range s) = Ideal.span (range (Function.update s p z)) := by
  have old (i : Fin d) (h : i ≠ p) : s i ∈ Ideal.span (range (Function.update s p z)) :=
    Ideal.subset_span ⟨i,Function.update_of_ne h _ _⟩
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i = p
    · subst i
      exact solve _ (Ideal.subset_span ⟨p,Function.update_self _ _ _⟩) old
    exact old i h
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : i = p
  · rwa [h,Function.update_self]
  rw [Function.update_of_ne h]
  exact Ideal.subset_span (mem_range_self i)

omit [IsLocalRing O] in
theorem exchange_block (s : Fin d → O) (l : Fin n ↪ Fin d)
    (hz : z ∈ Ideal.span (range (s ∘ l))) (p : Fin n)
    (solve : ∀ I : Ideal O, z ∈ I → (∀ i, i ≠ p → s (l i) ∈ I) → s (l p) ∈ I) :
    let t := Function.update s (l p) z
    Ideal.span (range s) = Ideal.span (range t) ∧
      Ideal.span (range (s ∘ l)) = Ideal.span (range (t ∘ l)) := by
  dsimp only
  constructor
  · apply exchange_span s (l p) (Ideal.span_mono (range_comp_subset_range _ _) hz)
    exact fun I h v => solve I h fun i e => v (l i) (l.injective.ne e)
  have eq : Function.update s (l p) z ∘ l = Function.update (s ∘ l) p z := by
    funext i
    by_cases h : i = p
    · simp [h]
    simp only [Function.comp_apply,Function.update_of_ne (l.injective.ne h),
      Function.update_of_ne h]
  rw [eq]
  exact exchange_span _ _ hz solve

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
