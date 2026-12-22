module

public import ANNS.ChapterIII.KazamaMatching

/-! # ANNS III.2.199. The nonconstant Laurent parts of a matching pair vanish -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
variable (A : Windows a) (c : Circular U) (hu : ‖u‖ = 1)

theorem fixed_zero {b v : ℂ} (d : Circular U) (hb : ‖b‖ < 1) (hv : ‖v‖ = 1)
    (hf : ZeroPart U R F)
    (e : ∀ z, ‖z‖ < R → ∀ w ∈ U,F (z,w) = F (b*z,v*w))
    (hz : ‖z‖ < R) (hw : w ∈ U) : F (z,w) = 0 := by
  have h : ∀ n : ℕ,step b v F n (z,w) = F (z,w) := by
    intro n
    change F (b^n*z,v^n*w) = F (z,w)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc,
        ← e _ ((contracted hb n z).trans_lt hz) _ (d.pow hv hw n),ih]
  have t := (sums d hb hv hf hz hw).tendsto_atTop_zero
  simp only [h] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

variable (f : E0 A U) (e : matched A (c hu) f)
include e

theorem neg_first (hz : ‖z‖ < A.l⁻¹) (hw : w ∈ U) :
    minus A.l A.M (rep f.1) (z,w) = 0 := by
  refine fixed_zero c A.contraction hu (negative_part (regular_rep f.1) A.pos A.first)
    ?_ hz hw
  intro v hv y hy
  exact ((match_seam A (c hu) f e hy).2 v hv).trans
    ((match_mid A (c hu) f e (c hu _ hy)).2 (a⁻¹*v)
      (preimage_lt (inv_ne_zero A.nz) A.inverse_width.le hv)).symm

theorem neg_second (hz : ‖z‖ < A.m⁻¹) (hw : w ∈ U) :
    minus A.m A.top (rep f.2) (z,w) = 0 :=
  ((match_mid A (c hu) f e hw).2 z hz).symm.trans
    (neg_first A c hu f e (hz.trans ((inv_lt_inv₀ A.mpos A.pos).mpr A.lm)) hw)

theorem pos_second (hz : ‖z‖ < A.top) (hw : w ∈ U) :
    rest A.m A.top (rep f.2) (z,w) = 0 := by
  have i : ‖u⁻¹‖ = 1 := by rw [norm_inv,hu,inv_one]
  have d (v : ℂ) (hv : ‖v‖ < A.top) (y : ℂ) (hy : y ∈ U) :
      plus A.m A.top (rep f.2) (v,y) = plus A.m A.top (rep f.2) (a⁻¹*v,u⁻¹*y) := by
    have k := preimage_lt (inv_ne_zero A.nz) A.inverse_top.le hv
    have g := (match_seam A (c hu) f e (c i _ hy)).1 _ k
    rw [mul_inv_cancel_left₀ A.nz,mul_inv_cancel_left₀ (nonzero hu)] at g
    exact g.symm.trans ((match_mid A (c hu) f e (c i _ hy)).1 _ (k.trans A.below))
  refine fixed_zero c A.contraction i (rest_part (regular_rep f.2) A.mpos A.second) ?_ hz hw
  intro v hv y hy
  have k := d 0 (by rw [norm_zero];exact A.top_pos) y hy
  rw [mul_zero] at k
  exact congrArg₂ (· - ·) (d v hv y hy) k

theorem pos_first (hz : ‖z‖ < A.M) (hw : w ∈ U) :
    rest A.l A.M (rep f.1) (z,w) = 0 := by
  have k := (match_mid A (c hu) f e hw).1
  have q : rest A.l A.M (rep f.1) (z,w) = rest A.m A.top (rep f.2) (z,w) :=
    congrArg₂ (· - ·) (k z hz) (k 0 (by rw [norm_zero];exact A.Mpos))
  exact q.trans (pos_second A c hu f e (hz.trans A.max_lt_top) hw)

theorem diagonal_match :
    diagonal A (bandMean A.mpos A.second f.2) = f := by
  apply Prod.ext
  · rw [← match_mean A (c hu) f e]
    apply band_ext
    rintro ⟨⟨z,w⟩,hz,hw⟩
    change readBand (embed A.l A.M _) _ = _
    rw [read_embed,mean_apply,read_eq]
    have j : ‖z⁻¹‖ < A.l⁻¹ := by
      rw [norm_inv]
      exact (inv_lt_inv₀ (A.pos.trans hz.1) A.pos).mpr hz.1
    have k := decompose (regular_rep f.1) A.pos A.first hz hw
    rw [pos_first A c hu f e hz.2 hw,neg_first A c hu f e j hw,zero_add,zero_add] at k
    exact k.symm
  apply band_ext
  rintro ⟨⟨z,w⟩,hz,hw⟩
  change readBand (embed A.m A.top _) _ = _
  rw [read_embed,mean_apply,read_eq]
  have j : ‖z⁻¹‖ < A.m⁻¹ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ (A.mpos.trans hz.1) A.mpos).mpr hz.1
  have k := decompose (regular_rep f.2) A.mpos A.second hz hw
  rw [pos_second A c hu f e hz.2 hw,neg_second A c hu f e j hw,zero_add,zero_add] at k
  exact k.symm

end ANNS.ChapterIII.Kazama.Suspension
