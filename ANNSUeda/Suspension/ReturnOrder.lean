module

public import ANNSUeda.Suspension.ReturnType
public import ANNSUeda.Suspension.Proposition72

/-! # ANNS IV.7. Computing the exact type with mathlib's analytic order, including infinite order. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve
variable {q n : ℕ}

def returnOrder (q : ℕ) : ENat :=
  analyticOrderAt (fun w => (S.f : ℂ → ℂ)^[q] w - w) (0:ℂ)

theorem return_top (q : ℕ) :
    S.returnOrder q = ⊤ ↔ (S.f : ℂ → ℂ)^[q] =ᶠ[𝓝 0] id := by
  rw [returnOrder,analyticOrderAt_eq_top]
  exact eventually_congr (Eventually.of_forall fun _ => sub_eq_zero)

theorem return_nat (q n : ℕ) :
    S.returnOrder q = n ↔
      ∃ H, Jet.Contact ((S.f : ℂ → ℂ)^[q]) id n H ∧ H 0 ≠ 0 := by
  have ha : AnalyticAt ℂ (fun w => (S.f : ℂ → ℂ)^[q] w - w) 0 :=
    (S.germ.iterate_analytic q).sub analyticAt_id
  rw [returnOrder,ha.analyticOrderAt_eq_natCast]
  simp only [sub_zero,smul_eq_mul,Jet.Contact,id_eq,and_left_comm,and_comm]

theorem order_positive (hm : S.μ^q = 1) {H : ℂ → ℂ}
    (hc : Jet.Contact ((S.f : ℂ → ℂ)^[q]) id n H) (h0 : H 0 ≠ 0) : 2 ≤ n := by
  rcases n with _|n
  · have h := hc.2.self_of_nhds
    rw [show (S.f : ℂ → ℂ)^[q] 0 = 0 from S.germ.iterate_fixed_zero q] at h
    simp at h
    exact (h0 h.symm).elim
  rcases n with _|n
  · have h := Jet.leading (S.germ.iterate_analytic q) analyticAt_id hc
    have hd : deriv ((S.f : ℂ → ℂ)^[q]) 0 = 1 := (S.germ.iterate_deriv q).deriv.trans hm
    change iteratedDeriv 1 ((S.f : ℂ → ℂ)^[q]) 0 - iteratedDeriv 1 (@id ℂ) 0 = (Nat.factorial 1 : ℂ) * H 0 at h
    simp only [iteratedDeriv_one,hd,(hasDerivAt_id (0:ℂ)).deriv,sub_self,
      Nat.factorial_one,Nat.cast_one,one_mul] at h
    exact (h0 h.symm).elim
  omega

theorem return_data (hq : 0 < q) (hm : S.μ^q = 1) (ht : S.returnOrder q ≠ ⊤) :
    ∃ n : ℕ, FiniteType S.center n ∧ S.returnOrder q = ↑(n+1) ∧ S.μ^n = 1 := by
  have h : ∃ m : ℕ, S.returnOrder q = m :=
    ⟨_,(ENat.natCast_toNat ht).symm⟩
  obtain ⟨m,he⟩ := h
  obtain ⟨H,hc,h0⟩ := (S.return_nat q m).mp he
  have h2 := S.order_positive hm hc h0
  cases m with
  | zero => omega
  | succ n =>
    exact ⟨n,S.exact_type_of_return hq hm (by omega) hc h0,he,S.return_resonance hc h0⟩

theorem exact_iff_return (hq : 0 < q) (hm : S.μ^q = 1) (n : ℕ) :
    FiniteType S.center n ↔ S.returnOrder q = ↑(n+1) := by
  constructor
  · intro hf
    have ht : S.returnOrder q ≠ ⊤ :=
      fun h => hf.not_infinite ((S.periodic_comparison hq hm).2.2.mpr ((S.return_top q).mp h))
    obtain ⟨m,hk,he,_⟩ := S.return_data hq hm ht
    rwa [hf.unique hk]
  · intro he
    obtain ⟨H,hc,h0⟩ := (S.return_nat q _).mp he
    have h2 := S.order_positive hm hc h0
    exact S.exact_type_of_return hq hm (by omega) hc h0

theorem infinite_iff_return (hq : 0 < q) (hm : S.μ^q = 1) :
    InfiniteType S.center ↔ S.returnOrder q = ⊤ :=
  (S.periodic_comparison hq hm).2.2.trans (S.return_top q).symm

theorem exponent_dvd_type (hq : 0 < q) (hm : S.μ^q = 1) (hf : FiniteType S.center n) :
    exponent S.smooth S.compact ∣ n := by
  obtain ⟨H,hc,h0⟩ := (S.return_nat q _).mp ((S.exact_iff_return hq hm n).mp hf)
  rw [S.exponent_eq (S.root_unit hq hm)]
  exact orderOf_dvd_of_pow_eq_one (S.return_resonance hc h0)

end Data

end
end ANNS.ChapterIV.Suspension
