module

public import ANNS.ChapterIII.ExhaustionPerturb

/-! # ANNS III.2.185. A strict potential with one zero, unchanged near the boundary -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Strict
open scoped Topology ContDiff
variable {n : ℕ} {r t c : ℝ}
open ANNS.RegularizedMax
variable (M : Kernel 1) {Ω K : Set (H n)} {p z : H n} {f g : H n → ℝ} {δ : ℝ}

def modified (p : H n) (r δ : ℝ) (f : H n → ℝ) (z : H n) :=
  rounded M r δ (f z) (distanceSq p z)

theorem modified_smooth {l : ℕ∞ω} (p : H n) (r : ℝ) (d : 0 < δ)
    (a : ContDiffAt ℝ l f z) (m : l ≤ ∞) : ContDiffAt ℝ l (modified M p r δ f) z :=
  rounded_smooth M r d a ((distance_smooth p).contDiffAt.of_le m)
    (FubiniStudy.sq_nonneg _) m

theorem modified_strict (p : H n) (d : 0 < δ) (a : ContDiffAt ℝ 2 f z)
    (b : StrictAt (Plane.ofReal (f - δ • (upperLog M r ∘ distanceSq p))) z) :
    StrictAt (Plane.ofReal (modified M p r δ f)) z := by
  have u : ContDiffAt ℝ 2 (distanceSq p) z := (distance_smooth _).contDiffAt.of_le (by simp)
  by_cases e : z = p
  · have w := at_zero M r d a.continuousAt u.continuousAt ((distance_zero p z).mpr e)
    exact (distance_strict p z).congr (w.symm.fun_comp ((↑) : ℝ → WithBot ℝ))
  have h : 0 < distanceSq p z := FubiniStudy.sq_pos (sub_ne_zero.mpr e)
  let g (x : H n) := pole M r δ (f x) (distanceSq p x)
  have t : ContDiffAt ℝ 2 g z :=
    (a.sub (contDiffAt_const.mul
      (((upper_smooth M r).contDiffAt.of_le (by simp)).comp z u))).add
      (contDiffAt_const.mul (u.log h.ne'))
  have v : StrictAt (Plane.ofReal g) z := by
    apply (b.add (log_psh p d) (isOpen_lt continuous_const (distance_smooth p).continuous) h).congr
    apply Filter.Eventually.of_forall
    intro y
    simp only [Plane.ofReal,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,
      smul_eq_mul,g,pole,WithBot.coe_add]
    exact add_comm _ _
  apply (regularized M t v u (distance_strict p z)).congr
  filter_upwards [u.continuousAt.eventually (lt_mem_nhds h)] with y hy
  change (↑(M.regularized (g y,distanceSq p y)) : WithBot ℝ) = ↑(modified M p r δ f y)
  rw [modified,rounded,ite_eq_left hy]

theorem local_parameter (p : H n) (r : ℝ) (o : IsOpen Ω) (a : ContDiffOn ℝ 2 f Ω)
    (b : StrictOn Ω (Plane.ofReal f)) (k : IsCompact K) (i : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ StrictOn K (Plane.ofReal (modified M p r δ f)) := by
  have c : ContDiff ℝ ∞ (upperLog M r ∘ distanceSq p) :=
    (upper_smooth M r).comp (distance_smooth p)
  obtain ⟨ε,e,l⟩ := perturb_compact o a b (c.contDiffOn.of_le (by simp)) k i
  have d := half_pos e
  exact ⟨ε/2,d,fun z hz => modified_strict M p d (a.contDiffAt (o.mem_nhds (i hz)))
    (l _ (by rw [abs_of_pos d]; exact half_lt_self e) z hz)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
