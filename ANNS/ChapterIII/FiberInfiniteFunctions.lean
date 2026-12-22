module

public import ANNS.ChapterIII.FiberPowerPullback

/-! # ANNS III.2.209. Infinite dimension of the compact-open holomorphic function space on a nonempty open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}

def polynomialMap (A : Opens ℂ) : Polynomial ℂ →ₗ[ℂ] Space A where
  toFun p := element (f := fun w => p.eval w) (fun w _ => p.differentiable.analyticAt w)
  map_add' p q := by
    apply values_ext
    intro z
    rw [element_eval,map_add,ContinuousMap.add_apply,element_eval,element_eval]
    exact Polynomial.eval_add
  map_smul' c p := by
    apply values_ext
    intro z
    rw [element_eval,RingHom.id_apply,map_smul,ContinuousMap.smul_apply,element_eval]
    exact Polynomial.eval_smul c p _

theorem polynomialMap_eval (p : Polynomial ℂ) (z : A) :
    values A (polynomialMap A p) z = p.eval z.val := rfl

theorem polynomialMap_injective (h : (A : Set ℂ).Nonempty) : Injective (polynomialMap A) := by
  obtain ⟨w,hw⟩ := h
  intro p q e
  apply Polynomial.eq_of_infinite_eval_eq
  refine (infinite_of_mem_nhds w (A.isOpen.mem_nhds hw)).mono ?_
  intro z hz
  exact congrArg (fun f => values A f ⟨z,hz⟩) e

theorem infinite_functions (h : (A : Set ℂ).Nonempty) : ¬ FiniteDimensional ℂ (Space A) := by
  intro t
  exact Polynomial.not_finite (FiniteDimensional.of_injective _ (polynomialMap_injective h))

theorem power_infinite {m : ℕ} (p : Radial A) (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (Space (powerImage A hm)) :=
  infinite_functions ⟨_,power_mem hm p.exists_radius.choose_spec.2⟩

end ANNS.ChapterIII.FiberExpansion.Laurent

