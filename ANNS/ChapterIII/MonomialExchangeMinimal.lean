module

public import ANNS.ChapterIII.MarkedHypersurfacePoint

/-! # ANNS III.2.71–72. Independence of every parameter from the remaining parameters modulo the square. -/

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

theorem parameter_minimal [IsNoetherianRing O] (t : Fin (n+1) → O)
    (h : maximalIdeal O = Ideal.span (range t))
    (e : ↑(n+1) ≤ ringKrullDim O) (i : Fin (n+1)) :
    t i ∉ Ideal.span (range (t ∘ i.succAbove)) ⊔ maximalIdeal O ^ 2 := by
  intro v
  have w : maximalIdeal O = Ideal.span (range (t ∘ i.succAbove)) ⊔ maximalIdeal O ^ 2 := by
    apply le_antisymm
    · rw [h] at v ⊢
      apply Ideal.span_le.mpr
      rintro _ ⟨k,rfl⟩
      by_cases u : k = i
      · rwa [u]
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq u
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨a,rfl⟩)
    · apply sup_le _ (Ideal.pow_le_self (by decide))
      rw [h]
      exact Ideal.span_mono (Set.range_comp_subset_range _ _)
  have a : (↑(n+1) : Dimension.Value) ≤ ↑n := e.trans (Along.parameter_drop _ w le_rfl)
  have : n+1 ≤ n := by exact_mod_cast a
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
