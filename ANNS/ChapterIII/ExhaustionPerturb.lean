module

public import ANNS.ChapterIII.ExhaustionBall
public import ANNS.ChapterIII.ExhaustionCutoff
public import ANNS.ChapterIII.LogSumPoles
public import ANNS.ChapterIII.StrictRegularizedMax

/-! # ANNS III.2.185. Uniform strictness for small perturbations and the logarithmic pole -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1490000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Strict
open scoped Topology ContDiff ComplexOrder
variable {n : ℕ} {r t c : ℝ}
open ANNS.RegularizedMax
variable (M : Kernel 1) {Ω K : Set (H n)} {p z : H n} {f g : H n → ℝ} {δ : ℝ}

/-- Uniformity in the parameter follows by compact induction on the
    local matrix perturbation estimate. -/
theorem perturb_compact (o : IsOpen Ω) (a : ContDiffOn ℝ 2 f Ω)
    (b : StrictOn Ω (Plane.ofReal f)) (c : ContDiffOn ℝ 2 g Ω)
    (k : IsCompact K) (i : K ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      StrictOn K (Plane.ofReal (f - t • g)) := by
  let P (S : Set (H n)) := ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
    StrictOn S (Plane.ofReal (f - t • g))
  apply k.induction_on (p := P)
  · exact ⟨1,one_pos,fun _ _ _ h => h.elim⟩
  · rintro A B j ⟨ε,d,u⟩
    exact ⟨ε,d,fun t v x hx => u t v x (j hx)⟩
  · rintro A B ⟨ε,d,u⟩ ⟨η,e,w⟩
    refine ⟨min ε η,lt_min d e,fun t v x hx => ?_⟩
    exact hx.elim (u t (lt_min_iff.mp v).1 x) (w t (lt_min_iff.mp v).2 x)
  · intro x hx
    obtain ⟨W,w,y,j,ε,d,u⟩ := small_matrix o a c (i hx)
      ((strict_iff o a).mp b x (i hx))
    refine ⟨W,mem_nhdsWithin_of_mem_nhds (w.mem_nhds y),ε,d,?_⟩
    intro t v z hz
    have n := o.mem_nhds (j hz)
    apply (strict_iff_at ((a.sub (smul_on c t)).contDiffAt n)).mpr
    change (Strict.matrix (f - t • g) z).PosDef
    rw [matrix_sub (a.contDiffAt n) ((smul_on c t).contDiffAt n),
      matrix_smul (c.contDiffAt n)]
    exact u t v z hz

theorem log_psh (p : H n) (d : 0 < δ) :
    Psh {z | 0 < distanceSq p z} (Plane.ofReal (fun z => δ * Real.log (distanceSq p z))) := by
  by_cases h : Nonempty (Fin n)
  · let F (i : Fin n) (z : H n) := z i - p i
    have u : IsOpen {z | 0 < distanceSq p z} :=
      isOpen_lt continuous_const (distance_smooth _).continuous
    have a (i) : AnalyticOnNhd ℂ (F i) {z | 0 < distanceSq p z} :=
      fun z _ => ((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z).sub analyticAt_const
    apply ((Poles.log_sum_psh u F a).scale_pos d u).congr u
    intro z hz
    have k : Poles.sumSq (fun i => F i z) ≠ 0 :=
      (show 0 < distanceSq p z from hz).ne'
    simp only [Function.comp_apply,Poles.potential,ite_eq_right k,scale,WithBot.map_coe]
    rfl
  have v : {z | 0 < distanceSq p z} = (∅ : Set (H n)) := by
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have e : z = p := funext (fun i => (h ⟨i⟩).elim)
    exact (lt_irrefl (0 : ℝ)) (lt_of_lt_of_eq hz ((distance_zero p z).mpr e))
  rw [v]
  exact (constant univ (0 : WithBot ℝ)).mono (empty_subset _)
    |>.congr isOpen_empty (fun _ e => e.elim)

/-- Strictness is preserved under the regularized maximum in a germ. -/
theorem regularized (a : ContDiffAt ℝ 2 f z) (b : StrictAt (Plane.ofReal f) z)
    (c : ContDiffAt ℝ 2 g z) (d : StrictAt (Plane.ofReal g) z) :
    StrictAt (Plane.ofReal (fun w => M.regularized (f w,g w))) z := by
  obtain ⟨W,w,hz,k⟩ := c2_near a
  obtain ⟨U,u,hw,t⟩ := c2_near c
  obtain ⟨V,i,o,y⟩ := _root_.mem_nhds_iff.mp (b.near.and d.near)
  have e : IsOpen (W ∩ U ∩ V) := (w.inter u).inter o
  exact Chain.example_4_9 M e (k.mono (fun _ l => l.1.1)) (t.mono (fun _ l => l.1.2))
    (fun _ l => (i l.2).1) (fun _ l => (i l.2).2) z ⟨⟨hz,hw⟩,y⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
