module

public import Oka.HilbertSamuelParameters
public import Oka.HilbertSamuelCofinality

/-! The degree of the Hilbert--Samuel polynomial for the maximal ideal equals the dimension of the module support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}
variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R V]

open IsLocalRing
open scoped ENat

omit [Module ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] in
theorem parameters [Nontrivial V] :
    ∃ J : Ideal R, (J.spanFinrank : WithBot ℕ∞) ≤ Module.supportDim R V ∧
      J ≤ maximalIdeal R ∧ ∃ n : ℕ, maximalIdeal R ^ n ≤ J ⊔ Module.annihilator R V := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  exact parameters_modulo (fun t => not_subsingleton V (Module.annihilator_eq_top_iff.mp t))

theorem support_upper [Nontrivial V] (h : FiniteBlocks (maximalIdeal R) V) :
    ((poly (numbers (maximalIdeal R) V)).natDegree : WithBot ℕ∞) ≤ Module.supportDim R V := by
  obtain ⟨J,l,t,k,v⟩ := parameters (R := R) (V := V)
  have u := h.cofinal v
  have p := numbers_series u (IsNoetherian.noetherian _)
  refine le_trans (Nat.cast_le.mpr ?_) l
  apply le_trans _ p.bound
  exact (numbers_law h (IsNoetherian.noetherian _)).degree_le p.poly_law
    (Eventually.of_forall (numbers_le u t))

variable [IsScalarTower ℂ R R]

theorem degree_dimension [Nontrivial V] (h : FiniteBlocks (maximalIdeal R) R)
    (t : FiniteBlocks (maximalIdeal R) V) :
    ((poly (numbers (maximalIdeal R) V)).natDegree : WithBot ℕ∞) = Module.supportDim R V :=
  le_antisymm (support_upper t) (support_lower h t (IsLocalRing.maximalIdeal.isMaximal R).ne_top)

theorem degree_ring (h : FiniteBlocks (maximalIdeal R) R) :
    ((poly (numbers (maximalIdeal R) R)).natDegree : WithBot ℕ∞) = ringKrullDim R := by
  rw [degree_dimension h h,Module.supportDim_self_eq_ringKrullDim]
end Oka.Grauert.HilbertSamuel
