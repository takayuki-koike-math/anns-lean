module

public import ANNSUedaBridge.SingularEscape

/-! # ANNS III.3.11. Compressed intervals for lifts of rotation conjugacies. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

def angle (t : ℝ) := (lift t).translationNumber

def Factor (t : ℝ) (H : CircleDeg1Lift) : Prop := ∀ x, H (lift t x) = H x + angle t

theorem Factor.iterate (e : Factor t H) (q : ℕ) (x : ℝ) :
    H ((lift t)^[q] x) = H x + q * angle t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply',e,ih,Nat.cast_succ]
    ring

def back (q : ℕ) (p : ℤ) (t x : ℝ) := (lift t)^[q] x - p

theorem Factor.drift (e : Factor t H) (q : ℕ) (p : ℤ) (n : ℕ) (x : ℝ) :
    H ((back q p t)^[n] x) = H x + n*(q*angle t - p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',back,sub_eq_add_neg,← Int.cast_neg,H.map_add_int,e.iterate,ih,
      Int.cast_neg,Nat.cast_succ]
    ring

theorem back_continuous (q : ℕ) (p : ℤ) (n : ℕ) (x : ℝ) :
    Continuous (fun t => (back q p t)^[n] x) := by
  have c (q : ℕ) : Continuous (fun w : ℝ × ℝ => (lift w.1)^[q] w.2) := by
    induction q with
    | zero => exact continuous_snd
    | succ q ih =>
      simp only [iterate_succ_apply']
      change Continuous (fun w : ℝ × ℝ => wave w.1 ((lift w.1)^[q] w.2))
      unfold wave
      fun_prop
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact ((c q).comp (continuous_id.prodMk ih)).sub continuous_const

/-- For each periodic-point-free interval at a rational angle we can make
the variation of *every* semiconjugacy arbitrarily small at nearby parameters. -/
theorem small_variation (hc : Continuous angle) (hab : a ≤ b)
    (h : (q:ℝ)*angle t = p) (hf : ∀ x ∈ Icc a b, (lift t)^[q] x ≠ x+p)
    (he : 0 < ε) : ∀ᶠ s in 𝓝 t, ∀ H, Factor s H → H b - H a < ε := by
  have g : Continuous (back q p t) := ((lift_continuous t).iterate q).sub continuous_const
  obtain ⟨n,h₁|h₁⟩ := escape g hab
    (fun x hx e => hf x hx (sub_eq_iff_eq_add.mp e))
  · have d : (n:ℝ)*(q*angle t-p) < ε := by rwa [h,sub_self,mul_zero]
    have c : Continuous (fun s => (n:ℝ)*(q*angle s-p)) := by fun_prop
    filter_upwards [(back_continuous q p n a).continuousAt.eventually (lt_mem_nhds h₁),
        c.continuousAt.eventually (gt_mem_nhds d)] with s hs h₂ H e
    have ht := H.monotone (show b < (back q p s)^[n] a from hs).le
    rw [e.drift] at ht
    change (n:ℝ)*(q*angle s-p) < ε at h₂
    linarith
  have d : -ε < (n:ℝ)*(q*angle t-p) := by rw [h,sub_self,mul_zero];linarith
  have c : Continuous (fun s => (n:ℝ)*(q*angle s-p)) := by fun_prop
  filter_upwards [(back_continuous q p n b).continuousAt.eventually (gt_mem_nhds h₁),
      c.continuousAt.eventually (lt_mem_nhds d)] with s hs h₂ H e
  have ht := H.monotone (show (back q p s)^[n] b < a from hs).le
  rw [e.drift] at ht
  change -ε < (n:ℝ)*(q*angle s-p) at h₂
  linarith

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
