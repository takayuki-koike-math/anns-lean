module

public import ANNS.ChapterIII.WeierstrassPlaneEquation

/-! # ANNS v1.2 p.516. Separation and immersion off the lattice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}


private theorem agree {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ n, iteratedDeriv n f x = iteratedDeriv n g x) :
    f =ᶠ[𝓝 x] g := by
  have he : analyticOrderAt (fun z ↦ f z - g z) x = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro m
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf.fun_sub hg)).mpr
    intro i _
    rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,h,sub_self]
  exact (analyticOrderAt_eq_top.mp he).mono fun _ e ↦ sub_eq_zero.mp e

private def solves (f : ℂ → ℂ) (x : ℂ) : Prop :=
  deriv (deriv f) =ᶠ[𝓝 x] fun z ↦ 6 * (f z * f z) - L.g₂ / 2

private theorem recurrence {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x)
    (h : solves L f x) (n : ℕ) :
    iteratedDeriv (n+1+1) f x =
      6 * (∑ i ∈ Finset.range (n+1),
        (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n-i) f x) -
      iteratedDeriv n (fun _ : ℂ ↦ L.g₂ / 2) x := by
  have hp := hf.fun_mul hf
  have hc : AnalyticAt ℂ (fun z ↦ 6 * (f z * f z)) x := analyticAt_const.fun_mul hp
  rw [iteratedDeriv_succ',iteratedDeriv_succ',Filter.EventuallyEq.iteratedDeriv_eq n h,
    iteratedDeriv_fun_sub hc.contDiffAt contDiffAt_const,
    iteratedDeriv_const_mul 6 hp.contDiffAt,iteratedDeriv_fun_mul hf.contDiffAt hf.contDiffAt]

private theorem uniqueness {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y)
    (e : solves L f x) (d : solves L g y) (h₀ : f x = g y) (h₁ : deriv f x = deriv g y)
    (n : ℕ) : iteratedDeriv n f x = iteratedDeriv n g y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simpa only [iteratedDeriv_zero] using h₀
    | 1 => simpa only [iteratedDeriv_one] using h₁
    | n+2 =>
      rw [recurrence L hf e,recurrence L hg d,iteratedDeriv_const,iteratedDeriv_const]
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      have hit := Finset.mem_range.mp hi
      rw [ih i (by omega),ih (n-i) (by omega)]

private theorem solves_p (hx : x ∉ L.lattice) : solves L ℘[L] x := by
  unfold solves
  rw [L.deriv_weierstrassP]
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hx] with z hz
  exact second L hz

/-- Equality of the two affine coordinates forces the points to be congruent. -/
theorem separate (hx : x ∉ L.lattice) (hy : y ∉ L.lattice)
    (he : ℘[L] x = ℘[L] y) (hd : ℘'[L] x = ℘'[L] y) :
    y - x ∈ L.lattice := by
  by_contra hu
  let c := y - x
  have ha : x + c = y := by unfold c; ring
  let f := fun z : ℂ ↦ ℘[L] (z+c)
  have hf (z : ℂ) (hz : z+c ∉ L.lattice) : AnalyticAt ℂ f z :=
    (L.analyticOnNhd_weierstrassP _ hz).comp (f := fun w : ℂ ↦ w + c) (analyticAt_id.add analyticAt_const)
  have hm : Meromorphic f := fun z ↦
    (L.meromorphic_weierstrassP (z+c)).comp_analyticAt
      (g := fun w : ℂ ↦ w+c) (analyticAt_id.add analyticAt_const)
  refine pole_obstruction L (x:=x) hm (hf 0 (by rw [zero_add]; exact hu)) ?_
  have hx' := L.analyticOnNhd_weierstrassP x hx
  have hy' := L.analyticOnNhd_weierstrassP y hy
  apply agree hx' (hf x (by rw [ha]; exact hy))
  intro n
  simp only [f,iteratedDeriv_comp_add_const,ha]
  exact uniqueness L hx' hy' (solves_p L hx) (solves_p L hy) he
    (by rw [L.deriv_weierstrassP,hd]) n

/-- At least one derivative is nonzero, including at a half-period. -/
theorem affine_immersion (hx : x ∉ L.lattice) :
    ℘'[L] x ≠ 0 ∨ deriv ℘'[L] x ≠ 0 := by
  by_contra! h
  let f := fun _ : ℂ ↦ ℘[L] x
  have hf : solves L f x := by
    have e := (second L hx).symm.trans h.2
    unfold solves
    filter_upwards with z
    simp [f,e]
  refine pole_obstruction L (x:=x) (f:=f) (fun z ↦ MeromorphicAt.const _ z) analyticAt_const ?_
  have ha := L.analyticOnNhd_weierstrassP x hx
  apply agree ha analyticAt_const
  exact uniqueness L ha analyticAt_const (solves_p L hx) hf rfl (by
    rw [L.deriv_weierstrassP,h.1]
    simp)

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
