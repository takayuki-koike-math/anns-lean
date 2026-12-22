module

public import ANNS.ChapterIII.WeierstrassRealWindow
public import ANNS.ChapterIII.WeierstrassRealLine
public import ANNS.ChapterIII.WeierstrassUnion

/-! # A single punctured parameter interval for all weighted determinants -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Topology Metric ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {I Y : Type} {n d : ℕ}

theorem counts_of_tests (a : Y → Fin n → ℂ) (b : I → Fin d → Y → ℂ) (y z : Y)
    (h : ∀ t, test a b t y = 0 ↔ test a b t z = 0) :
    ((proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {z}).ncard ∧
    ∀ i, (cut a b i ∩ (proj a) ⁻¹' {y}).ncard = (cut a b i ∩ (proj a) ⁻¹' {z}).ncard := by
  have eq (s : Option I) : (active (roots (a y)) (testWeight b s y)).card =
      (active (roots (a z)) (testWeight b s z)).card :=
    active_card_eq fun k => h (s,k)
  have ht : ((proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {z}).ncard := by
    rw [total_count,total_count]
    exact eq none
  refine ⟨ht,fun i => ?_⟩
  rw [cut_count,cut_count,ht]
  exact congrArg (_ - ·) (eq (some i))

theorem punctured_test {D : Base 1 → ℂ} (h : AnalyticAt ℝ D 0) :
    ∃ p : Prop, ∀ᶠ x in 𝓝 (0 : Base 1), x ≠ 0 → (D x = 0 ↔ p) := by
  let e : Base 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have he : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.continuous.tendsto 0
  have ha : AnalyticAt ℝ (D ∘ e.symm) 0 := h.comp_of_eq (e.symm.analyticAt _) (map_zero _)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · refine ⟨True,?_⟩
    filter_upwards [he.eventually hz] with y hy
    simp only [Function.comp_apply,e.symm_apply_apply] at hy
    exact fun _ => iff_true_intro hy
  refine ⟨False,?_⟩
  filter_upwards [he.eventually (eventually_nhdsWithin_iff.mp hz)] with y hy
  simp only [Function.comp_apply,e.symm_apply_apply] at hy
  exact fun hne => iff_false_intro (hy (show e y ≠ 0 from (map_ne_zero_iff e e.injective).mpr hne))

variable {f : Space 1 → ℝ} {g : I → Space 1 → ℝ} {U : Set (Base 1)} {W : Set ℝ}
    {a : Base 1 → Fin n → ℂ} {b : I → Fin n → Base 1 → ℂ}

def UniformTests (a : Base 1 → Fin n → ℂ) (b : I → Fin n → Base 1 → ℂ)
    (A : Set (Base 1)) : Prop :=
  ∀ y ∈ A, y ≠ 0 → ∀ z ∈ A, z ≠ 0 → ∀ t, (test a b t y = 0 ↔ test a b t z = 0)

theorem RealWindow.punctured [Finite I] (h : RealWindow f g U W a b) :
    ∃ r : ℝ, 0 < r ∧ ball 0 r ⊆ U ∧ UniformTests a b (ball 0 r) := by
  choose p hp using fun t => punctured_test (analytic_tests h.coeff h.rest t 0 h.center)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (h.base.mem_nhds h.center) (eventually_all.mpr hp))
  exact ⟨r,hr,fun _ hy => (hs hy).1,fun _ hy hy' _ hz hz' t =>
    ((hs hy).2 t hy').trans ((hs hz).2 t hz').symm⟩

def side (A : Set (Base 1)) (s : ℝ) := {x ∈ A | 0 < s * x 0}

theorem side_open {A : Set (Base 1)} (ha : IsOpen A) (s : ℝ) : IsOpen (side A s) :=
  ha.inter (isOpen_lt continuous_const (continuous_const.mul (continuous_apply _)))

theorem side_contractible {r s : ℝ} (hr : 0 < r) (hs : s = 1 ∨ s = -1) :
    ContractibleSpace (side (ball 0 r) s) := by
  have hc : Convex ℝ (side (ball 0 r) s) := by
    change Convex ℝ (ball (0 : Base 1) r ∩ {x | 0 < s * x 0})
    refine (convex_ball (0 : Base 1) r).inter ?_
    intro x hx y hy u v hu hv huv
    change 0 < s * x 0 at hx
    change 0 < s * y 0 at hy
    change 0 < s * (u * x 0 + v * y 0)
    rw [show s * (u * x 0 + v * y 0) = u * (s * x 0) + v * (s * y 0) by ring]
    rcases hu.eq_or_lt with he | he
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos (by linarith) hy)
    · exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hv hy.le)
  apply hc.contractibleSpace
  refine ⟨fun _ => s * (r/2),?_,?_⟩
  · rw [Metric.mem_ball,dist_zero_right]
    apply (pi_norm_lt_iff hr).mpr
    intro i
    rcases hs with rfl | rfl <;> simp [abs_of_pos hr,Real.norm_eq_abs] <;> linarith
  · change 0 < s * (s * (r/2))
    rcases hs with rfl | rfl <;> simp [hr]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
