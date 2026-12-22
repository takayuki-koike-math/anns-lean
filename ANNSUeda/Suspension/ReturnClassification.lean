module

public import ANNSUeda.Suspension.ReturnOrder

/-! # ANNS IV.7. The contact invariant is independent of the chosen return. -/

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

variable {q m n : ℕ}

theorem return_independent (hq : 0 < q) (hm : S.μ^q = 1)
    (hr : 0 < m) (he : S.μ^m = 1) : S.returnOrder q = S.returnOrder m := by
  by_cases ht : S.returnOrder q = ⊤
  · exact ht.trans ((S.infinite_iff_return hr he).mp ((S.infinite_iff_return hq hm).mpr ht)).symm
  obtain ⟨k,hk,hv,_⟩ := S.return_data hq hm ht
  exact hv.trans ((S.exact_iff_return hr he k).mp hk).symm

theorem finite_exponent (hq : 0 < q) (hm : S.μ^q = 1) (hf : FiniteType S.center n) :
    (orderOf S.μ ∣ n) ∧ NormalPower S.smooth S.compact n := by
  have hu := S.root_unit hq hm
  have hd := S.exponent_dvd_type hq hm hf
  rw [S.exponent_eq hu] at hd
  exact ⟨hd,(S.power_iff hu n).mpr (orderOf_dvd_iff_pow_eq_one.mp hd)⟩

theorem return_iff_tubular (hq : 0 < q) (hm : S.μ^q = 1) :
    S.returnOrder q = ⊤ ↔ S.Tubular :=
  (S.return_top q).trans (((S.germ.periodic_iff hq hm).symm.trans
    ⟨S.germ.periodic_linearizes,fun h => ⟨q,hq,S.germ.iterate_id h hm⟩⟩).trans S.proposition_4_7_2.1)

theorem finite_iff_nontrivial (hq : 0 < q) (hm : S.μ^q = 1) :
    (∃! n,FiniteType S.center n) ↔ ¬ S.comparison.TrivialNear S.center := by
  rw [S.finite_iff_iterate hq hm,← S.return_top q,S.return_iff_tubular hq hm,S.proposition_4_7_2.2]

theorem exact_of_return_expansion {H : ℂ → ℂ} (hq : 0 < q) (hm : S.μ^q = 1)
    (ha : AnalyticAt ℂ H 0) (h0 : H 0 ≠ 0)
    (h : ∀ᶠ w in 𝓝 (0:ℂ),(S.f : ℂ → ℂ)^[q] w = w + w^(n+1) * H w) :
    FiniteType S.center n := by
  apply (S.exact_iff_return hq hm n).mpr
  refine (S.return_nat _ _).mpr ⟨H,⟨ha,?_⟩,h0⟩
  filter_upwards [h] with w hw
  rw [hw,id_eq,add_sub_cancel_left]

end Data

end
end ANNS.ChapterIV.Suspension
