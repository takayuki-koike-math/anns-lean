module

public import Oka.VariationConstant

/-! An injective action by a nilpotent forces the module to be zero. For one parameter in a domain the converse uses torsion freeness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing RingTheory.Sequence
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

variable (M) {l : List R}

theorem zero_of_nil {r : R} (h : IsSMulRegular M r) (e : IsNilpotent r) : Subsingleton M := by
  obtain ⟨n,hn⟩ := e
  refine ⟨fun v w => (h.pow n) ?_⟩
  simp only [hn,zero_smul]

theorem not_all_nil (h : IsWeaklyRegular M l) (p : 0 < l.length)
    (t : ¬ Subsingleton M) : ¬ ∀ r ∈ l, IsNilpotent r := by
  intro e
  cases l with
  | nil => simp at p
  | cons r l =>
    exact t (zero_of_nil M ((isWeaklyRegular_cons_iff _ _ _).mp h).1
      (e r (List.mem_cons_self ..)))

theorem regular_one [IsDomain R] [Module.IsTorsionFree R M]
    (p : l.length = 1) (t : ¬ ∀ r ∈ l, IsNilpotent r) : IsWeaklyRegular M l := by
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp p
  have hr : r ≠ 0 := by
    intro h
    exact t (by simp [h])
  exact (isWeaklyRegular_singleton_iff _ _).mpr
    (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hr))
end Oka.Grauert.Variation
