module

public import ANNSUedaBridge.AdicMapLimit
public import ANNS.ChapterI.GermOrder
public import ANNS.ChapterI.GermConvergent
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # ANNS IV.2.22–24. The actual convergent germs and their Taylor polynomials -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace AnalyticLine
open FormalPrinciple.Change.Tower ANNS.HolomorphicGerm PowerSeries

abbrev vanishing (c : ℂ) : Ideal (O c) := Ideal.span {w c}
abbrev Series := PowerSeries ℂ
abbrev axis : Ideal Series := Ideal.span {X}

theorem order_filter (c : ℂ) (n : ℕ) (a : O c) :
    a ∈ vanishing c ^ n ↔ taylor c a ∈ axis ^ n := by
  rw [vanishing,axis,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,Ideal.mem_span_singleton,
    ← IsDiscreteValuationRing.addVal_le_iff_dvd,← order_taylor,← order_taylor,
    map_pow,taylor_w,order_X_pow,X_pow_dvd_iff,nat_le_order_iff]

theorem polynomial_converges (p : Polynomial ℂ) : Converges (p : Series) := by
  apply convergence_iff.mpr
  refine ⟨1,by norm_num,fun z _ => ?_⟩
  apply summable_of_ne_finset_zero (s := p.support)
  intro n hn
  rw [Polynomial.notMem_support_iff] at hn
  simp only [Polynomial.coeff_coe,hn,zero_mul]

theorem dense (c : ℂ) : DenseMap (vanishing c) axis (taylor c) where
  orders := order_filter c
  approx n b := by
    obtain ⟨a,ha⟩ := (taylor_range c).mpr (polynomial_converges (trunc n b))
    refine ⟨a,?_⟩
    rw [ha,axis,Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro i hi
    rw [map_sub,coeff_coe_trunc_of_lt hi,sub_self]

end AnalyticLine
end
end ANNS.ChapterIV.JetTopology
