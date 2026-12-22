module

public import ANNS.ChapterIII.FiberLaurentCalculus
public import ANNS.ChapterIII.KazamaContraction

/-! # ANNS III.2.205. The plane, the punctured plane and both open discs -/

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

def Radius (A : Opens ℂ) (R : ℝ) : Prop := 0 < R ∧ (R:ℂ) ∈ A

structure Radial (A : Opens ℂ) : Prop where
  exists_radius : ∃ R, Radius A R
  shrink : ∀ {z w : ℂ}, w ∈ A → z ≠ 0 → ‖z‖ ≤ ‖w‖ → z ∈ A

theorem plane : Radial ⊤ := ⟨⟨1,zero_lt_one,trivial⟩,fun _ _ _ => trivial⟩

theorem punctured : Radial starPlane :=
  ⟨⟨1,zero_lt_one,star_mem.mpr (by simp)⟩,fun _ hn _ => star_mem.mpr hn⟩

theorem disk (b : Bool) (hr : 0 < r) : Radial (disc b r) := by
  refine ⟨⟨r/2,half_pos hr,from_star (Complex.ofReal_ne_zero.mpr (half_pos hr).ne') ?_⟩,
    fun h p q => from_star p (q.trans_lt (mem_disc.mp h).1)⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
  exact half_lt_self hr

theorem Radial.circular (h : Radial A) : Circular A := by
  intro v hv w hw
  by_cases p : w = 0
  · simpa [p] using hw
  exact h.shrink hw (mul_ne_zero (nonzero hv) p) (by rw [norm_mul,hv,one_mul])

theorem Radial.contains (h : Radial A) (hz : z ∈ A) (p : z ≠ 0) :
    Radius A ‖z‖ := by
  have t := norm_pos_iff.mpr p
  exact ⟨t,h.shrink hz (Complex.ofReal_ne_zero.mpr t.ne') (by simp)⟩

theorem Radius.out (q : Radius A R) : ∃ S, R < S ∧ Radius A S := by
  obtain ⟨ε,hε,d⟩ := Metric.mem_nhds_iff.mp
    ((A.isOpen.preimage Complex.continuous_ofReal).mem_nhds (show R ∈ Complex.ofReal ⁻¹' (A:Set ℂ) from q.2))
  refine ⟨R + ε/2,lt_add_of_pos_right _ (half_pos hε),
    q.1.trans (lt_add_of_pos_right _ (half_pos hε)),d ?_⟩
  rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hε)]
  exact half_lt_self hε

theorem Radial.le (h : Radial A) (q : Radius A R) (p : z ≠ 0) (d : ‖z‖ ≤ R) : z ∈ A :=
  h.shrink q.2 p (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.1];exact d)

theorem Radial.circle (h : Radial A) (q : Radius A R) : Loop R ⊆ (A : Set ℂ) :=
  fun _ hz => h.le q (nz q.1 hz) (mem_sphere_zero_iff_norm.mp hz).le

theorem Radial.annular (h : Radial A) (q : Radius A R) (p : Radius A ρ) :
    ∃ r S, 0 < r ∧ R ∈ Ioo r S ∧ ρ ∈ Ioo r S ∧ annulus r S ⊆ (A : Set ℂ) := by
  have e : Radius A (max R ρ) := by
    rcases le_total R ρ with d|d
    · rw [max_eq_right d];exact p
    · rw [max_eq_left d];exact q
  obtain ⟨S,hS,t⟩ := e.out
  have l := lt_min q.1 p.1
  have a := half_lt_self l
  refine ⟨_,S,half_pos l,⟨a.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hS⟩,
    ⟨a.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hS⟩,?_⟩
  exact fun _ hz => h.le t (norm_pos_iff.mp ((half_pos l).trans hz.1)) hz.2.le

end ANNS.ChapterIII.FiberExpansion.Laurent
