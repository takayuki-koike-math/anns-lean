module

public import ANNS.ChapterIII.PerezRegularPart

/-! # ANNS III.3.22. The normalized maps omitting points of the compactum

The quotient Q satisfies F(t) = t Q(t), Q(0) = 1. Its derivative at zero
is the second Taylor coefficient of F. This construction does not use a
coefficient estimate, a domain boundary parametrization or an area theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {a b : ℂ}

def diskQuotient (h : OpenPartialHomeomorph ℂ ℂ) (a t : ℂ) : ℂ :=
  regularPart h 0 / (regularPart h t - t * a)

def diskMap (h : OpenPartialHomeomorph ℂ ℂ) (a t : ℂ) : ℂ :=
  t * diskQuotient h a t

private theorem denom_ne (hh : ExteriorHolomorphic K h) (ha : a ∈ K)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (nt : t ≠ 0) : h t⁻¹ - a ≠ 0 := by
  rw [mem_ball, dist_zero_right] at ht
  have h1 : 1 < ‖t⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr ht
  exact sub_ne_zero.mpr (fun e => hh.toExterior.avoids h1 (e.symm ▸ ha))

theorem diskMap_eq (h : OpenPartialHomeomorph ℂ ℂ) (a : ℂ) {t : ℂ} (nt : t ≠ 0) :
    diskMap h a t = regularPart h 0 / (h t⁻¹ - a) := by
  rw [diskMap, diskQuotient, regularPart_eval h nt, ← mul_sub, mul_div_assoc',
    mul_div_mul_left _ _ nt]

theorem diskQuotient_regular (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K) :
    DifferentiableOn ℂ (diskQuotient h a) (ball 0 1) := by
  obtain ⟨hd,hu⟩ := hh.regularPart_unit hk
  have nd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : regularPart h t - t * a ≠ 0 := by
    by_cases nt : t = 0
    · rw [nt,zero_mul,sub_zero]
      exact hu 0 (mem_ball_self zero_lt_one)
    rw [regularPart_eval h nt, ← mul_sub]
    exact mul_ne_zero nt (denom_ne hh ha ht nt)
  intro t ht
  exact ((differentiableAt_const (regularPart h 0)).div
    ((hd.differentiableAt (isOpen_ball.mem_nhds ht)).sub
      (differentiableAt_id.mul_const a)) (nd t ht)).differentiableWithinAt

theorem diskQuotient_one (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (a : ℂ) :
    diskQuotient h a 0 = 1 := by
  rw [diskQuotient,zero_mul,sub_zero]
  exact div_self ((hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one))

theorem second_coefficient (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (a : ℂ) :
    HasDerivAt (diskQuotient h a)
      ((a - deriv (regularPart h) 0) / regularPart h 0) 0 := by
  obtain ⟨hd,hu⟩ := hh.regularPart_unit hk
  have hc := hu 0 (mem_ball_self zero_lt_one)
  have f := (hd.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)).hasDerivAt
  have g := f.sub ((hasDerivAt_id' (0 : ℂ)).mul_const a)
  have d := (hasDerivAt_const (0 : ℂ) (regularPart h 0)).div g (by simpa using hc)
  simp only [Pi.sub_apply,zero_mul,sub_zero,one_mul] at d
  convert d using 1 <;> first | rfl | (field_simp; ring)

theorem diskMap_normalized (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K) :
    DifferentiableOn ℂ (diskMap h a) (ball 0 1) ∧
    diskMap h a 0 = 0 ∧ HasDerivAt (diskMap h a) 1 0 := by
  refine ⟨differentiableOn_id.mul (hh.diskQuotient_regular hk ha),zero_mul _,?_⟩
  have d := (hasDerivAt_id' (0 : ℂ)).mul (hh.second_coefficient hk a)
  simp only [zero_mul,add_zero,one_mul,hh.diskQuotient_one hk] at d
  exact d

theorem diskMap_injective (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K) :
    InjOn (diskMap h a) (ball 0 1) := by
  have hc := (hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one)
  have nz (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (nt : t ≠ 0) : diskMap h a t ≠ 0 := by
    rw [diskMap_eq h a nt]
    exact div_ne_zero hc (denom_ne hh ha ht nt)
  have mem (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (nt : t ≠ 0) : t⁻¹ ∈ h.source := by
    rw [mem_ball, dist_zero_right] at ht
    rw [hh.toExterior.source_iff,norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr ht
  intro x hx y hy he
  by_cases nx : x = 0
  · rw [nx, (hh.diskMap_normalized hk ha).2.1] at he
    exact nx.trans (of_not_not fun ny => nz y hy ny he.symm).symm
  by_cases ny : y = 0
  · rw [ny, (hh.diskMap_normalized hk ha).2.1] at he
    exact (nz x hx nx he).elim
  rw [diskMap_eq h a nx, diskMap_eq h a ny,div_eq_mul_inv,div_eq_mul_inv,
    mul_right_inj' hc, inv_inj, sub_left_inj] at he
  exact inv_inj.mp (h.injOn (mem x hx nx) (mem y hy ny) he)

theorem diskMap_omits (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (ha : a ∈ K) (hb : b ∈ K) (hne : b ≠ a) :
    regularPart h 0 / (b - a) ∉ diskMap h a '' ball 0 1 := by
  have hc := (hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one)
  rintro ⟨t,ht,he⟩
  by_cases nt : t = 0
  · rw [nt, (hh.diskMap_normalized hk ha).2.1] at he
    exact div_ne_zero hc (sub_ne_zero.mpr hne) he.symm
  rw [diskMap_eq h a nt,div_eq_mul_inv,div_eq_mul_inv,mul_right_inj' hc,inv_inj,
    sub_left_inj] at he
  exact denom_ne hh hb ht nt (sub_eq_zero.mpr he)

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
