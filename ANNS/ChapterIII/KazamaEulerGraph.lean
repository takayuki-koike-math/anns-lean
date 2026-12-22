module

public import ANNS.ChapterIII.KazamaEuler

/-! # ANNS III.2.203. A closed linear relation for rotation against the Euler derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Euler

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology UniformConvergence
variable {u z : ℂ} {θ : ℝ} {n : ℕ} {U : Opens ℂ}

variable (p : stable u starPlane)

abbrev E := Space starPlane

def Solves (f b : E) : Prop := ∀ z : starPlane, eval z (operator p b) = atPoint z f

def graph : Submodule ℂ (E × E) where
  carrier := {x | Solves p x.1 x.2}
  add_mem' := by
    intro x y hx hy z
    change eval z (operator p (x.2+y.2)) = atPoint z (x.1+y.1)
    rw [map_add,map_add,map_add,hx z,hy z]
  zero_mem' := by
    intro z
    change eval z (operator p 0) = atPoint z 0
    rw [map_zero,map_zero,map_zero]
  smul_mem' := by
    intro a x h z
    change eval z (operator p (a • x.2)) = atPoint z (a • x.1)
    rw [map_smul,map_smul,map_smul,h z]

theorem graph_closed : IsClosed (graph p : Set (E × E)) := by
  change IsClosed {x : E × E | ∀ z : starPlane, eval z (operator p x.2) = atPoint z x.1}
  rw [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq
    ((eval z).continuous.comp ((operator p).continuous.comp continuous_snd))
    ((atPoint z).continuous.comp continuous_fst)

def forgetSolution : graph p →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E E).comp (graph p).subtypeL

def measure : graph p →L[ℂ] ℂ :=
  gap.comp ((ContinuousLinearMap.snd ℂ E E).comp (graph p).subtypeL)

theorem open_projection (h : ∀ f : E, ∃ b : E, Solves p f b) : IsOpenMap (forgetSolution p) := by
  let : CompleteSpace (graph p) := (graph_closed p).isComplete.completeSpace_coe
  let : IsUniformAddGroup (graph p) := (graph p).toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology (graph p) :=
    IsInducing.firstCountableTopology (f:=(graph p).subtype) .subtypeVal
  let : ContinuousSMul ℝ (graph p) := IsScalarTower.continuousSMul ℂ
  let : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
  let : LocallyConvexSpace ℝ (graph p) :=
    (PolynormableSpace.withSeminorms ℂ (graph p)).toLocallyConvexSpace
  apply FrechetOpen.isOpenMap_frechet ((forgetSolution p).restrictScalars ℝ)
  intro f
  obtain ⟨b,hb⟩ := h f
  exact ⟨⟨(f,b),hb⟩,rfl⟩

theorem gap_power_solution (hu : ‖u‖ = 1) (k : Nonresonant u)
    (hn : 0 < n) (x : graph p) (e : forgetSolution p x = operator p (power n)) :
    1 ≤ ‖measure p x‖ := by
  have j : Solves p (forgetSolution p x) x.val.2 := x.property
  rw [e] at j
  have a : operator p x.val.2 = operator p ((n:ℂ) • power n) :=
    values_ext fun z => (j z).trans (diff_atPoint p z n)
  change 1 ≤ ‖gap x.val.2‖
  rw [gap_eq p hu k a,map_smul,norm_smul,Complex.norm_natCast]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (gap_power hn)

theorem bound_of_solutions (hu : ‖u‖ = 1) (k : Nonresonant u)
    (h : ∀ f : E, ∃ b : E, Solves p f b) : Bound u := by
  by_contra d
  obtain ⟨m,hm,he⟩ := fast_subsequence d
  have t : {x | ‖measure p x‖ < 1} ∈ 𝓝 (0 : graph p) :=
    (isOpen_lt (measure p).continuous.norm continuous_const).mem_nhds (by simp)
  have j := (open_projection p h).image_mem_nhds t
  rw [map_zero] at j
  have s : Tendsto (fun i => operator p (power (m i))) atTop (𝓝 0) := by
    have r := tendsto_subtype_rng.mp (tendsto_powers p he)
    change Tendsto (fun i => operator p (power (m i))) atTop (𝓝 (operator p 0)) at r
    rw [map_zero] at r
    exact r
  obtain ⟨i,x,hx,ex⟩ := (s.eventually j).exists
  exact (not_lt_of_ge (gap_power_solution p hu k (hm i) x ex)) hx

theorem unsolvable (hu : ‖u‖ = 1) (k : Nonresonant u) (d : ¬ Bound u) :
    ∃ f : E, ∀ b : E, ¬ Solves p f b := by
  by_contra! t
  exact d (bound_of_solutions p hu k t)

end ANNS.ChapterIII.Kazama.Euler

