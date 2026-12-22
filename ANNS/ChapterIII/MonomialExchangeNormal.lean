module

public import ANNS.ChapterIII.MonomialExchangeMinimal

/-! # ANNS III.2.71–72. A coefficient which is a unit at a free normal slot. -/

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
theorem solve_at_unit (t c : Fin n → O) (e : ∑ i, c i * t i = z)
    (j : Fin n) (u : IsUnit (c j)) (I : Ideal O) (hz : z ∈ I)
    (v : ∀ i, i ≠ j → t i ∈ I) : t j ∈ I := by
  have h : c j * t j + ∑ i ∈ Finset.univ.erase j, c i * t i = z :=
    (Finset.add_sum_erase _ (fun i => c i * t i) (Finset.mem_univ j)).trans e
  have y : ∑ i ∈ Finset.univ.erase j, c i * t i ∈ I := by
    apply Ideal.sum_mem
    intro k hk
    exact I.mul_mem_left _ (v k (Finset.mem_erase.mp hk).1)
  have a : c j * t j ∈ I := (eq_sub_of_add_eq h).symm ▸ I.sub_mem hz y
  obtain ⟨r,hr⟩ := u.exists_left_inv
  have k := I.mul_mem_left r a
  rwa [← mul_assoc,hr,one_mul] at k

theorem normal_generator (t : Fin n → O) (m : ∀ i, t i ∈ maximalIdeal O)
    (u : z ∈ Ideal.span (range t)) (v : z ∉ J ⊔ maximalIdeal O ^ 2) :
    ∃ j, t j ∉ J ∧ ∀ I : Ideal O, z ∈ I → (∀ i, i ≠ j → t i ∈ I) → t j ∈ I := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp u
  by_contra h
  apply v
  rw [← hc]
  apply Ideal.sum_mem
  intro j _
  by_cases hj : t j ∈ J
  · exact Ideal.mem_sup_left (J.mul_mem_left _ hj)
  by_cases h' : IsUnit (c j)
  · exact (h ⟨j,hj,solve_at_unit t c hc j h'⟩).elim
  apply Ideal.mem_sup_right
  rw [pow_two]
  exact Ideal.mul_mem_mul (show c j ∈ maximalIdeal O from h') (m j)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
