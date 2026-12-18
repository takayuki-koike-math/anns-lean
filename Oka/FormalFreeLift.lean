module

public import Oka.FormalFreeApproximate

/-! Any lifts of the first reductions of a formal basis are already a genuine basis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalFree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K I H : Type} [CommRing K] [Fintype I] [AddCommGroup H] [Module K H]
variable (J : Ideal K) (w : I → AdicCompletion J H) (v : I → H) {n m : ℕ}
variable [IsLocalRing K] [IsNoetherianRing K] [Module.Finite K H] (hj : J ≠ ⊤)

include hj

omit [IsNoetherianRing K] in
theorem spanning (t : Matches J w v 1)
    (s : Function.Surjective (Fintype.linearCombination (AdicCompletion J K) w)) :
    Function.Surjective (Fintype.linearCombination K v) := by
  apply LinearMap.range_eq_top.mp
  have jac : J ≤ Ring.jacobson K :=
    (IsLocalRing.le_maximalIdeal hj).trans
      ((IsLocalRing.maximalIdeal_le_jacobson ⊥).trans Ideal.jacobson_bot.le)
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top jac
  intro y _
  obtain ⟨z,hz⟩ := s (AdicCompletion.of J H y)
  obtain ⟨a,h⟩ := compare J w v t z
  rw [hz,AdicCompletion.of_apply,AdicCompletion.of_apply] at h
  have he : y - Fintype.linearCombination K v a ∈ (J ^ 1 • ⊤ : Submodule K H) :=
    (Submodule.Quotient.eq _).mp h
  rw [pow_one] at he
  exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,he,add_sub_cancel _ _⟩

theorem lifting (t : Matches J w v 1)
    (s : Function.Bijective (Fintype.linearCombination (AdicCompletion J K) w)) :
    Function.Bijective (Fintype.linearCombination K v) := by
  let e := LinearEquiv.ofBijective _ s
  let f := AdicCompletion.map J (Fintype.linearCombination K v)
  let d := FormalDetection.input J I
  have r : Function.Surjective f :=
    AdicCompletion.map_surjective J (spanning J w v hj t s.surjective)
  have i : Function.Injective (e.symm.toLinearMap.comp (f.comp d.toLinearMap)) :=
    Module.End.injective_of_surjective _ _
    (e.symm.surjective.comp (r.comp d.surjective))
  refine (FormalDetection.bijective J hj _).mp ⟨?_,r⟩
  intro x y h
  obtain ⟨x,rfl⟩ := d.surjective x
  obtain ⟨y,rfl⟩ := d.surjective y
  exact congrArg d (i (congrArg e.symm h))

theorem lift_basis (s : Function.Bijective (Fintype.linearCombination (AdicCompletion J K) w))
    (n : ℕ) : ∃ v, Function.Bijective (Fintype.linearCombination K v) ∧ Matches J w v n := by
  obtain ⟨v,t⟩ := approximate J w (max n 1)
  exact ⟨v,lifting J w v hj (down J w v t (le_max_right _ _)) s,
    down J w v t (le_max_left _ _)⟩
end Oka.Grauert.FormalFree
