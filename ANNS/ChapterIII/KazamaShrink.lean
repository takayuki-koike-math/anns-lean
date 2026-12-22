module

public import ANNS.ChapterIII.KazamaFibre

/-! # ANNS III.2.200. After restriction, each class equals the class of its constant term -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
variable {W : Opens ℂ} {r s : ℝ}

variable {b : Bool}

def coefficient (f : Space (disc b r)) : ℂ :=
  let F := extend (values (disc b r) f)
  if b then head r F 0 else F 0

theorem solution_near (hu : ‖u‖ = 1) (d : Bound u) (hr : 0 < r)
    (f : Space (disc b r)) :
    ∃ (s : ℝ) (g : ℂ → ℂ),0 < s ∧ s < r ∧ AnalyticOnNhd ℂ g (disc b s) ∧
      ∀ z ∈ disc b s,g (u*z) - g z =
        extend (values (disc b r) f) z - coefficient f := by
  cases b
  · have h := analytic f
    rw [full_disc] at h
    obtain ⟨s,p,t,a,e⟩ := disc_solution d hu hr h.differentiableOn
    refine ⟨s,_,p,t,by rw [full_disc];exact a,?_⟩
    intro z hz
    exact e z (mem_ball_zero_iff.mpr (mem_disc.mp hz).1)
  · obtain ⟨s,g,p,t,a,e⟩ := punctured_solution d hu hr (as_punctured f)
    refine ⟨s,g,p,t,?_,?_⟩
    · exact fun z hz => a z ((mem_disc.mp hz).2 rfl) (mem_disc.mp hz).1
    exact fun z hz => e z ((mem_disc.mp hz).2 rfl) (mem_disc.mp hz).1

theorem shrink (hu : ‖u‖ = 1) (d : Bound u) (hr : 0 < r)
    (f : Space (disc b r)) :
    ∃ s : ℝ, 0 < s ∧ ∃ l : s < r,
      res (stable_disc hu b r) (stable_disc hu b s) (narrow b l.le)
        (proj (stable_disc hu b r) f) = constClass (stable_disc hu b s) (coefficient f) := by
  obtain ⟨s,g,p,t,a,e⟩ := solution_near hu d hr f
  let j := stable_disc hu b s
  refine ⟨s,p,t,?_⟩
  rw [res_proj]
  apply (Submodule.Quotient.eq (operator j).range
    (x:=cut (narrow b t.le) f) (y:=constSection (disc b s) (coefficient f))).mpr
  refine ⟨element a,values_ext fun z => ?_⟩
  change values (disc b s) (operator j (element a)) z = _
  rw [values_formula,element_eval,element_eval,map_sub,ContinuousMap.sub_apply,cut_eval,const_eval]
  have k := e z.val z.property
  rw [extend_eq _ (narrow b t.le z.property)] at k
  exact k

theorem shrink_class (hu : ‖u‖ = 1) (d : Bound u) (hr : 0 < r)
    (x : Coker (stable_disc hu b r)) :
    ∃ (s : ℝ) (c : ℂ),0 < s ∧ ∃ l : s < r,
      res (stable_disc hu b r) (stable_disc hu b s) (narrow b l.le) x =
        constClass (stable_disc hu b s) c := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  obtain ⟨s,p,l,e⟩ := shrink hu d hr f
  exact ⟨s,coefficient f,p,l,e⟩

end ANNS.ChapterIII.Kazama
