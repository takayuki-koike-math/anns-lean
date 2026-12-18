module

public import ANNS.ChapterIII.InitialDirection

/-! # ANNS III.2.61. Orders add under products on smooth spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open scoped Weierstrass

variable [FiniteDimensional ℂ E]

theorem germ_mul (a b : HolGerm E) :
    pointOrder (a*b) = pointOrder a + pointOrder b := by
  let := noetherian E
  by_cases ha : a = 0
  · rw [ha,zero_mul,pointOrder_eq_top.mpr rfl,top_add]
  by_cases hb : b = 0
  · rw [hb,mul_zero,pointOrder_eq_top.mpr rfl,add_top]
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (mt pointOrder_eq_top.mp ha)
  obtain ⟨s,hs⟩ := ENat.ne_top_iff_exists.mp (mt pointOrder_eq_top.mp hb)
  obtain ⟨v,ha',hb'⟩ := common_line hr.symm hs.symm
  rw [← hr,← hs]
  apply le_antisymm
  · have h := pointOrder_le_radial (a * b) v
    rwa [radial_mul,ha',hb'] at h
  rw [← Nat.cast_add,maximal_power,pow_add]
  exact Ideal.mul_mem_mul (maximal_power.mp hr.le) (maximal_power.mp hs.le)

omit [FiniteDimensional ℂ E] in
theorem germ_one : pointOrder (1 : HolGerm E) = 0 := by
  by_contra hn
  have h : (↑(1 : ℕ) : ℕ∞) ≤ pointOrder (1 : HolGerm E) := by
    simpa only [Nat.cast_one] using Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hn)
  rw [maximal_power,pow_one] at h
  exact one_ne_zero (show (1 : ℂ) = 0 by simpa using (show value (1 : HolGerm E) = 0 from h))

theorem germ_pow (a : HolGerm E) (k : ℕ) :
    pointOrder (a ^ k) = k • pointOrder a := by
  induction k with
  | zero => rw [pow_zero,germ_one,zero_smul]
  | succ k ih => rw [pow_succ,germ_mul,ih,succ_nsmul]

open ComplexGeometry ANNS.ChapterII.Ringed

variable {R : LocRingSpC} {x : R.space}

theorem pointOrder_mul (h : IsComplexManifold R) (u v : LocalRing R x) :
    pointOrder (u*v) = pointOrder u + pointOrder v := by
  let e := h.chart.germs x
  rw [← pointOrder_equiv e,← pointOrder_equiv e u,← pointOrder_equiv e v,map_mul,germ_mul]

theorem pointOrder_pow (h : IsComplexManifold R) (u : LocalRing R x) (k : ℕ) :
    pointOrder (u^k) = k • pointOrder u := by
  let e := h.chart.germs x
  rw [← pointOrder_equiv e,← pointOrder_equiv e u,map_pow,germ_pow]

end ANNS.ChapterIII.VanishingOrder
