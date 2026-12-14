module

public import ANNS.ChapterI.HolomorphicFunctionRing
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # A boundary-pole interpolation sequence for Exercise I.7

A nearest point of the complement gives a disk contained in the domain.
A simple pole at that boundary point takes a sequence inside the disk to N.
This avoids requiring the general Riemann mapping theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Metric AffineMap

namespace ANNS.BoundaryInterpolation

def point (a b : ℂ) (n : ℕ) : ℂ := lineMap a b ((n : ℝ)/(n+1))
def coordinate (a b z : ℂ) : ℂ := (a-b)/(z-b)-1

theorem point_mem_ball {a b : ℂ} (hab : a ≠ b) (n : ℕ) :
    point a b n ∈ ball a (dist a b) := by
  rw [mem_ball,point,dist_lineMap_left,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)/(n+1))]
  have hq : (n : ℝ)/(n+1)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact mul_lt_of_lt_one_left (dist_pos.mpr hab) hq

theorem coordinate_point {a b : ℂ} (hab : a ≠ b) (n : ℕ) :
    coordinate a b (point a b n)=n := by
  have hn : (n : ℂ)+1 ≠ 0 := by
    exact_mod_cast (show (n : ℝ)+1 ≠ 0 by positivity)
  have hab' : a-b ≠ 0 := sub_ne_zero.mpr hab
  have he : point a b n-b=(a-b)/((n : ℂ)+1) := by
    simp only [point,lineMap_apply,vsub_eq_sub,vadd_eq_add,Complex.real_smul]
    push_cast
    field_simp [hn]
    ring
  unfold coordinate
  rw [he]
  field_simp [hn,hab']
  ring

theorem exists_pole_data {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (hproper : U ≠ univ) :
    ∃ a ∈ U,∃ b ∉ U,a ≠ b ∧ ball a (dist a b) ⊆ U := by
  obtain ⟨a,ha⟩ := hne
  have hc : Uᶜ.Nonempty := by
    by_contra hn
    apply hproper
    apply eq_univ_of_forall
    intro z
    by_contra hz
    exact hn ⟨z,hz⟩
  obtain ⟨b,hb,hd⟩ := hU.isClosed_compl.exists_infDist_eq_dist hc a
  refine ⟨a,ha,b,hb,ne_of_mem_of_not_mem ha hb,?_⟩
  intro z hz
  by_contra hn
  have hle : infDist a Uᶜ ≤ dist a z := infDist_le_dist_of_mem hn
  rw [hd] at hle
  have hlt := mem_ball.mp hz
  rw [dist_comm] at hlt
  exact (not_lt_of_ge hle) hlt

theorem differentiableOn_coordinate {U : Set ℂ} {a b : ℂ} (hb : b ∉ U) :
    DifferentiableOn ℂ (coordinate a b) U := by
  apply DifferentiableOn.sub_const
  apply DifferentiableOn.div (differentiableOn_const _) (differentiableOn_id.sub_const b)
  intro z hz
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hb)

end ANNS.BoundaryInterpolation
