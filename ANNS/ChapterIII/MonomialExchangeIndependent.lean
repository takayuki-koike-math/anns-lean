module

public import ANNS.ChapterIII.MonomialExchangeBlock

/-! # ANNS III.2.71–72. An equation independent of the boundary parameters at each incident point. -/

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

theorem Boundary.independent_equation (b : Boundary (augmented W D)) (h : x ∈ W) :
    ∃ (u : LocalRing R x) (I : Ideal (LocalRing R x)),
      (vanishing R W).atPoint x = Ideal.span {u} ∧
      (∀ j : through D x, (vanishing R (D j.val)).atPoint x ≤ I) ∧
      u ∉ I ⊔ maximalIdeal (LocalRing R x) ^ 2 := by
  let a := head D h
  obtain ⟨t⟩ := b.charts x
  obtain ⟨v⟩ := t.basis
  generalize t.dim = d at v
  cases d with
  | zero => exact Fin.elim0 (v.slot a)
  | succ n =>
    let := ((corollary_2_5 b.manifold).2 x).1
    let i := v.slot a
    let I := Ideal.span (range (v.param ∘ i.succAbove))
    have e : ↑(n+1) ≤ ringKrullDim (LocalRing R x) :=
      (Dimension.smooth (R := R) (x := x) (n := n+1) v.dim).ge
    refine ⟨v.param i,I,v.equation a,?_,parameter_minimal v.param v.gen e i⟩
    intro j
    let y := keep W D x j
    have w : v.slot y ≠ i := v.slot.injective.ne (keep_ne D h j)
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq w
    change (vanishing R (augmented W D y.val)).atPoint x ≤ I
    rw [v.equation,Ideal.span_singleton_le_iff_mem,← hk]
    exact Ideal.subset_span ⟨k,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
