module

public import ANNSUedaBridge.SmallCyclesRoot

/-! # ANNS III.3.14–15, IV.7.4. Equivalent frequent inequalities for (256). -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


theorem cremer_iff :
    Cremer d A μ ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, A^n * bound d μ n < ε := by
  let a := fun n : ℕ => ENNReal.ofReal (A^n * bound d μ n)
  let x := liminf a atTop
  change x = 0 ↔ _
  constructor
  · intro he ε hε
    have he' : liminf a atTop < ENNReal.ofReal ε := he.trans_lt (ENNReal.ofReal_pos.mpr hε)
    exact (frequently_lt_of_liminf_lt (h := he')).mono
      fun _ hn => (ENNReal.ofReal_lt_ofReal_iff hε).mp hn
  intro h
  apply le_antisymm _ (bot_le : (0:ENNReal) ≤ x)
  by_contra! hh
  let t := min x 1
  have hp : 0 < t := lt_min hh one_pos
  have hn : t ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hr := ENNReal.toReal_pos hp.ne' hn
  have he : x ≤ ENNReal.ofReal (t.toReal/2) :=
    liminf_le_of_frequently_le ((h _ (half_pos hr)).mono
      fun n hy => ENNReal.ofReal_le_ofReal hy.le)
  have hs := (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
  rw [ENNReal.ofReal_toReal hn] at hs
  exact (lt_irrefl x) ((he.trans_lt hs).trans_le (min_le_left _ _))

theorem Cremer.index (h : Cremer d A μ) {ε : ℝ} (he : 0 < ε) (N : ℕ) :
    ∃ n, N < n ∧ A^n * bound d μ n < ε := by
  obtain ⟨n,hn,ht⟩ := frequently_atTop.mp (cremer_iff.mp h ε he) (N+1)
  exact ⟨n,hn,ht⟩

end
end ANNS.ChapterIII.SmallCycles
