module

public import ANNS.ChapterIII.LocalBlowLabelPass

/-! # ANNS III.2.71–72. A growing exhaustion and invariants for a locally finite family of analytic parts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing
open Depth
variable {C : Set R.space} {x : R.space} {y : T.space}

open Branches IdentityGluing.Neighbourhoods
variable {Y H : Set R.space}

/-- Locally finite analytic parts. Different parts are allowed to meet
on W, and their bounds need not have a common upper bound. -/
structure Labels (R : LocRingSpC) (W : Set R.space) where
  part : ℕ → Set R.space
  bound : ℕ → ℕ
  label : ∀ n, Label R W (part n) (bound n)
  finite : LocallyFinite part
  apart : ∀ {m n}, m ≠ n → ∀ x ∈ part m, x ∉ W → x ∉ part n
  cover : ∀ x ∈ singular R, x ∉ W → ∃ n, x ∈ part n

namespace Labels
variable (e : Labels R W)

/-- Complement of the parts still to be treated. -/
def region (n : ℕ) : Opens R.space where
  carrier := (⋃ i : Ici n, e.part i.val)ᶜ
  is_open' := ((e.finite.comp_injective (Subtype.val_injective (p := (· ∈ Ici n)))).isClosed_iUnion
    (fun i => analytic_closed (e.label i.val).analytic)).isOpen_compl

theorem mem_region : x ∈ e.region n ↔ ∀ j, n ≤ j → x ∉ e.part j := by
  constructor
  · intro hx j hj v
    exact hx (mem_iUnion.mpr ⟨⟨j,hj⟩,v⟩)
  intro h v
  obtain ⟨j,u⟩ := mem_iUnion.mp v
  exact h j j.property u

theorem grows : Monotone e.region := by
  intro i j v x hx
  exact e.mem_region.mpr fun d l => e.mem_region.mp hx d (v.trans l)

theorem reaches (x : R.space) : ∃ n, x ∈ e.region n := by
  obtain ⟨m,v⟩ := (e.finite.point_finite x).bddAbove
  exact ⟨m+1,e.mem_region.mpr fun d l u => Nat.not_lt.mpr (v (show d ∈ {k | x ∈ e.part k} from u)) l⟩

theorem avoids (hx : x ∈ e.part n) : x ∉ e.region n :=
  fun a => e.mem_region.mp a n le_rfl hx

/-- The previously cleared region is recorded on the original base;
the bounds for later parts are recorded upstairs. -/
structure State (n : ℕ) where
  obj : LocRingSpC
  map : obj ⟶ R
  modif : ModificationByCenters map (singular R)
  cleared : ∀ x ∈ singular obj, map.val.base x ∈ e.region n → map.val.base x ∈ W
  future : ∀ j, n ≤ j → Label obj (map.val.base ⁻¹' W) (map.val.base ⁻¹' e.part j) (e.bound j)

def start (h : IsComplexSpace R) (r : Reduced R) : e.State 0 where
  obj := R
  map := 𝟙 R
  modif := .identity h r (SingularLocus.analytic h) (dense_outside h r)
  cleared := by
    intro x hx t
    by_contra v
    obtain ⟨j,u⟩ := e.cover x hx v
    exact e.mem_region.mp t j (Nat.zero_le j) u
  future := fun j _ => e.label j

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
