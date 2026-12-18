module

public import Oka.DepthRelative
public import Mathlib.RingTheory.KrullDimension.Field

/-! Dimension and depth from parameters generating the maximal ideal of a regular local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Depth
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 198000
open RingTheory Sequence IsLocalRing
open scoped ENat
variable {R : Type} [CommRing R]
variable {M N V L : Type} [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup L] [Module R L]
variable {p q I : Ideal R} {n k d : ℕ} {x : R} {l : List R}

def HasParameters (R : Type) [CommRing R] [IsLocalRing R] (n : ℕ) : Prop :=
  ∃ l : List R, l.length = n ∧ IsWeaklyRegular R l ∧ Ideal.ofList l = maximalIdeal R

variable [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
theorem HasParameters.regular (t : HasParameters R n) :
    ∃ l : List R, l.length = n ∧ Sequence.IsRegular R l ∧
      (∀ x ∈ l, x ∈ maximalIdeal R) ∧ Ideal.ofList l = maximalIdeal R := by
  obtain ⟨l,h,a,b⟩ := t
  have y : ∀ x ∈ l, x ∈ maximalIdeal R := by
    intro x hx
    rw [← b]
    exact Ideal.subset_span hx
  exact ⟨l,h,Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R y a,y,b⟩

theorem HasParameters.dimension (t : HasParameters R n) : ringKrullDim R = n := by
  obtain ⟨l,rfl,a,_,b⟩ := t.regular
  have z : ringKrullDim (R ⧸ maximalIdeal R) = 0 :=
    ringKrullDim_eq_zero_of_field (ResidueField R)
  rw [← ringKrullDim_add_length_eq_ringKrullDim_of_isRegular l a,b,z,zero_add]

theorem HasParameters.depth (t : HasParameters R n) : (n : ℕ∞) ≤ value R R := by
  obtain ⟨l,rfl,a,y,_⟩ := t.regular
  rw [value,IsLocalRing.depth_eq_sSup_length_isRegular]
  exact le_sSup ⟨l,a,y,rfl⟩
end Oka.Grauert.Depth
