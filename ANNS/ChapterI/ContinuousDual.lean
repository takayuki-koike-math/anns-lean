module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Complex.Basic

/-! # ANNS I.6.9–10: continuous duals and the transpose

The norm dual and the weak-star dual are kept distinct. The closure bar in
I.6.10(iii) is essential. Its proof uses separation in the quotient by a closed
subspace. Appendix pp. 822–823 proves the same Hahn–Banach consequences.
-/

@[expose] public section

open Set Topology

namespace ANNS.Dual

/-- The vector space of continuous complex-linear functionals from I.6.9. -/
abbrev TopologicalDual (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] :=
  V →L[ℂ] ℂ

section Normed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Precomposition as a linear map between the continuous duals. -/
noncomputable def transposeLinear (T : X →L[ℂ] Y) : StrongDual ℂ Y →ₗ[ℂ] StrongDual ℂ X where
  toFun φ := φ.comp T
  map_add' φ ψ := ContinuousLinearMap.add_comp φ ψ T
  map_smul' a φ := ContinuousLinearMap.smul_comp a φ T

/-- The norm-continuous transpose of a continuous linear map. -/
noncomputable def transpose (T : X →L[ℂ] Y) : StrongDual ℂ Y →L[ℂ] StrongDual ℂ X :=
  (transposeLinear T).mkContinuous ‖T‖ fun φ ↦ by
    simpa only [transposeLinear, LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using
      φ.opNorm_comp_le T

@[simp] theorem transpose_apply (T : X →L[ℂ] Y) (φ : StrongDual ℂ Y) (x : X) :
    transpose T φ x = φ (T x) := rfl

/-- The same transpose on the weak-star duals is continuous for pointwise convergence. -/
noncomputable def weakTranspose (T : X →L[ℂ] Y) : WeakDual ℂ Y →L[ℂ] WeakDual ℂ X where
  toLinearMap := StrongDual.toWeakDual.toLinearMap.comp
    ((transposeLinear T).comp WeakDual.toStrongDual.toLinearMap)
  cont := WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.eval_continuous (T x)

@[simp] theorem weakTranspose_apply (T : X →L[ℂ] Y) (φ : WeakDual ℂ Y) (x : X) :
    weakTranspose T φ x = φ (T x) := rfl

/-- Functionals vanishing on a specified subspace, in the norm dual. -/
def annihilator (M : Submodule ℂ Y) : Submodule ℂ (StrongDual ℂ Y) where
  carrier := {φ | ∀ y ∈ M, φ y = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg y hy; simp [hf y hy, hg y hy]
  smul_mem' := by intro a f hf y hy; simp [hf y hy]

@[simp] theorem mem_annihilator (M : Submodule ℂ Y) (φ : StrongDual ℂ Y) :
    φ ∈ annihilator M ↔ ∀ y ∈ M, φ y = 0 := Iff.rfl

/-- Vectors annihilated by a specified subspace of the continuous dual. -/
def preannihilator (S : Submodule ℂ (StrongDual ℂ Y)) : Submodule ℂ Y where
  carrier := {y | ∀ φ ∈ S, φ y = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy φ hφ; simp [hx φ hφ, hy φ hφ]
  smul_mem' := by intro a x hx φ hφ; simp [hx φ hφ]

@[simp] theorem mem_preannihilator (S : Submodule ℂ (StrongDual ℂ Y)) (y : Y) :
    y ∈ preannihilator S ↔ ∀ φ ∈ S, φ y = 0 := Iff.rfl

/-- The kernel description in I.6.10(iv). -/
theorem ker_transpose (T : X →L[ℂ] Y) : (transpose T).ker = annihilator T.range := by
  ext φ
  simp only [LinearMap.mem_ker, mem_annihilator, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact ContinuousLinearMap.ext_iff

/-- Hahn–Banach separation from the closure of a subspace, via its Hausdorff quotient. -/
theorem exists_separating_closure (M : Submodule ℂ Y) {y : Y}
    (hy : y ∉ M.topologicalClosure) :
    ∃ φ : StrongDual ℂ Y, (∀ x ∈ M, φ x = 0) ∧ φ y ≠ 0 := by
  let N := M.topologicalClosure
  let : IsClosed (N : Set Y) := M.isClosed_topologicalClosure
  have hz : N.mkQ y ≠ 0 := fun h ↦ hy ((Submodule.Quotient.mk_eq_zero N).mp h)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hz
  refine ⟨f.comp N.mkQL, fun x hx ↦ ?_, hf⟩
  change f (N.mkQ x) = 0
  have hx0 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (M.le_topologicalClosure hx)
  rw [hx0, map_zero]

/-- A subspace's closure is precisely its double annihilator. -/
theorem preannihilator_annihilator (M : Submodule ℂ Y) :
    preannihilator (annihilator M) = M.topologicalClosure := by
  ext y
  constructor
  · intro hy
    by_contra hn
    obtain ⟨φ, hφ, hne⟩ := exists_separating_closure M hn
    exact hne (hy φ hφ)
  · intro hy φ hφ
    exact (closure_minimal hφ φ.isClosed_ker) hy

/-- The submodule form of I.6.10(iii), with the actual topological closure. -/
theorem closure_range (T : X →L[ℂ] Y) :
    T.range.topologicalClosure = preannihilator (transpose T).ker := by
  rw [ker_transpose, preannihilator_annihilator]

end Normed

end ANNS.Dual

namespace ANNS.ChapterI

/-- I.6.9: an algebraic functional belongs to the topological dual exactly when continuous. -/
theorem definition_6_9 {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (f : V →ₗ[ℂ] ℂ) :
    (∃ g : Dual.TopologicalDual V, g.toLinearMap = f) ↔ Continuous f := by
  exact ⟨fun ⟨g, h⟩ ↦ h ▸ g.continuous, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The topology comparison accompanying I.6.9. -/
theorem definition_6_9_toWeakDual :
    Continuous (StrongDual.toWeakDual : StrongDual ℂ X → WeakDual ℂ X) :=
  NormedSpace.Dual.toWeakDual_continuous

/-- Banach–Alaoglu in the discussion after I.6.9: the unit ball is weak-star compact. -/
theorem banachAlaoglu_6_9 :
    IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) 1) :=
  WeakDual.isCompact_closedBall 0 1

/-- I.6.10(i): the transpose has operator norm at most that of the original map. -/
theorem mini_6_10_i (T : X →L[ℂ] Y) : ‖Dual.transpose T‖ ≤ ‖T‖ :=
  (Dual.transpose T).opNorm_le_bound (norm_nonneg T) fun φ ↦ by
    simpa only [Dual.transpose, LinearMap.mkContinuous_apply, Dual.transposeLinear,
      LinearMap.coe_mk, AddHom.coe_mk, mul_comm] using φ.opNorm_comp_le T

/-- I.6.10(ii): the canonical evaluation embedding is an isometry. -/
theorem mini_6_10_ii : Isometry (NormedSpace.inclusionInDoubleDual ℂ X) :=
  (NormedSpace.inclusionInDoubleDualLi ℂ (E := X)).isometry

/-- I.6.10(iii): the closure of the image, not the image alone, is the annihilator. -/
theorem mini_6_10_iii (T : X →L[ℂ] Y) :
    closure (Set.range T) = {y | ∀ φ : StrongDual ℂ Y, Dual.transpose T φ = 0 → φ y = 0} := by
  change (T.range.topologicalClosure : Set Y) = (Dual.preannihilator (Dual.transpose T).ker : Set Y)
  rw [Dual.closure_range]

/-- I.6.10(iv), as an equality of actual continuous-dual subspaces. -/
theorem mini_6_10_iv (T : X →L[ℂ] Y) : (Dual.transpose T).ker = Dual.annihilator T.range :=
  Dual.ker_transpose T

/-- I.6.10(v). In fact, the domain itself need not be complete. -/
theorem mini_6_10_v : CompleteSpace (StrongDual ℂ X) := inferInstance

end ANNS.ChapterI
