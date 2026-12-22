module

public import ANNSUeda.Suspension.DefiningLinear
public import ANNSUeda.Suspension.PeriodicLinear

/-! # ANNS IV.7. The sharp finite-type and periodicity criterion for torsion multiplier. -/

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

theorem root_periodic_iff {n : ℕ} (hn : 0 < n) (h : S.μ ^ n = 1) :
    S.germ.Periodic ↔ InfiniteType S.center := by
  let hu := S.root_unit hn h
  constructor
  · intro p
    exact (S.linearizes hu (S.germ.periodic_linearizes p)).infinite.infiniteType
  · intro hi
    have hl := (theorem_8_13_iff S.smooth S.compact S.connected (S.order hu)
      (torsion_criterion S.smooth S.compact S.connected _ (S.torsion hn h))).1.mp hi
    exact ⟨n,hn,S.germ.iterate_id (S.linearizable_of_linearizes hu hl) h⟩

/-- Koike–Ogawa, Theorem 1.2(i), in the convention of (309). -/
theorem finite_iff_nonperiodic (ht : IsOfFinOrder S.μ) :
    (∃! m, FiniteType S.center m) ↔ ¬ S.germ.Periodic := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  refine ⟨?_,S.finite_type ht⟩
  rintro ⟨m,hm,_⟩ hp
  exact hm.2.2 ((S.root_periodic_iff hn h).mp hp m)

/-- Any exponent killing the multiplier can be used in the test. -/
theorem finite_iff_iterate {n : ℕ} (hn : 0 < n) (h : S.μ ^ n = 1) :
    (∃! m, FiniteType S.center m) ↔ ¬ (S.f : ℂ → ℂ)^[n] =ᶠ[𝓝 0] id :=
  (S.finite_iff_nonperiodic (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,h⟩)).trans
    (not_congr (S.germ.periodic_iff hn h))

theorem periodic_comparison {n : ℕ} (hn : 0 < n) (h : S.μ ^ n = 1) :
    (InfiniteType S.center ↔ S.Isomorphic S.model) ∧
    (InfiniteType S.center ↔ (S.system (S.root_unit hn h)).Linearizes) ∧
    (InfiniteType S.center ↔ (S.f : ℂ → ℂ)^[n] =ᶠ[𝓝 0] id) := by
  have f : InfiniteType S.center ↔ S.germ.Linearizable :=
    (S.root_periodic_iff hn h).symm.trans
      ⟨S.germ.periodic_linearizes,fun a => ⟨n,hn,S.germ.iterate_id a h⟩⟩
  exact ⟨f.trans S.model_iff.symm,f.trans (S.unitary_linearization_iff _).symm,
    (S.root_periodic_iff hn h).symm.trans (S.germ.periodic_iff hn h)⟩

end Data

end
end ANNS.ChapterIV.Suspension
