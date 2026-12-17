module

public import ANNS.ChapterIII.TransformCurrent

/-! # ANNS III.1, p.373. Pullback on currents by the inverse chart on test forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open MeasureTheory Positivity

open Transport

theorem current_exists (h : Biholomorphic F G U V) (T : Field (Current V) n) :
    ∃ S : Field (Current U) n, ∀ η, action U S η = action V T (pullTest h.symm η) := by
  induction T using TensorProduct.inductionOn with
  | tmul a v => exact ⟨transform h a v,transform_action h a v⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,fun η ↦ by rw [map_add,map_add,LinearMap.add_apply,hu,hv,LinearMap.add_apply]⟩

def pullCurrent (h : Biholomorphic F G U V) : Field (Current V) n →ₗ[ℂ] Field (Current U) n where
  toFun T := (current_exists h T).choose
  map_add' T S := by
    apply action_ext
    intro φ a
    rw [(current_exists h _).choose_spec,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      (current_exists h T).choose_spec,(current_exists h S).choose_spec]
  map_smul' c T := by
    apply action_ext
    intro φ a
    rw [RingHom.id_apply,(current_exists h _).choose_spec,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,(current_exists h T).choose_spec]

theorem pullCurrent_action (h : Biholomorphic F G U V) (T : Field (Current V) n) (η : Field (Test U) n) :
    action U (pullCurrent h T) η = action V T (pullTest h.symm η) :=
  (current_exists h T).choose_spec η

theorem pullCurrent_pure (h : Biholomorphic F G U V) (T : Current V) (v : Alg n) :
    pullCurrent h (T ⊗ₜ[ℂ] v) = transform h T v := by
  apply action_ext
  intro φ a
  rw [pullCurrent_action,transform_action]

theorem pullCurrent_cancel (h : Biholomorphic F G U V) (T : Field (Current U) n) :
    pullCurrent h (pullCurrent h.symm T) = T := by
  apply action_ext
  intro φ a
  rw [pullCurrent_action,pullCurrent_action,pullTest_cancel]

def currentEquiv (h : Biholomorphic F G U V) : Field (Current V) n ≃ₗ[ℂ] Field (Current U) n :=
  LinearEquiv.ofLinearMap (pullCurrent h) (pullCurrent h.symm)
    (LinearMap.ext (pullCurrent_cancel h)) (LinearMap.ext (pullCurrent_cancel h.symm))

theorem component_current (h : Biholomorphic F G U V) (T : Current V) (v : Alg n)
    (d : Alg n →ₗ[ℂ] ℂ) (φ : Test U) :
    component d (pullCurrent h (T ⊗ₜ[ℂ] v)) φ = T (weightMap h v d φ) := by
  rw [pullCurrent_pure]
  exact (sample_component ((distributionTable U).eval φ) d (transform h T v)).trans
    (tested_transform h T v φ d)

end ANNS.ChapterIII.Bidegree
