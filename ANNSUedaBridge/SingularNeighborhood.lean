module

public import ANNSUedaBridge.SingularConcentration

/-! # ANNS III.3.11. Every rational parameter has a neighborhood with concentrated factors. -/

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

theorem near_rational (hc : Continuous angle) (hq : 0 < q) (h : (q:ℝ)*angle t = p)
    (he : 0 < δ) : ∀ᶠ s in 𝓝 t, Concentrated δ s := by
  let z := (finite_periodic t p hq).toFinset
  obtain ⟨m,hm,hb⟩ := fine he z
  let s := Finset.range m ∩ touched m z
  have h₁ : s ⊆ Finset.range m := Finset.inter_subset_left
  have h₂ : mass id m s < δ := by
    rw [length]
    refine lt_of_le_of_lt ?_ hb
    have hs : s ⊆ touched m z := Finset.inter_subset_right
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card hs
  have ht : ∀ᶠ v in 𝓝 t, ∀ i ∈ Finset.range m \ s,
      ∀ H, Factor v H → H (node m (i+1)) - H (node m i) < δ/(m+1:ℝ) := by
    apply (eventually_all_finset (Finset.range m \ s)).mpr
    intro i hi
    have ⟨hi₁,hi₂⟩ := Finset.mem_sdiff.mp hi
    have h₃ := Finset.mem_range.mp hi₁
    apply small_variation hc (node_mono m (Nat.le_succ i)) h _ (by positivity)
    intro x hx h₄
    have h₅ : x ∈ Icc (0:ℝ) 1 :=
      ⟨(node_mem hm h₃.le).1.trans hx.1,hx.2.trans (node_mem hm h₃).2⟩
    exact hi₂ (Finset.mem_inter.mpr ⟨hi₁,touched_mem hm
      ((Set.Finite.mem_toFinset _).mpr ⟨h₅,h₄⟩) hx⟩)
  filter_upwards [ht] with v hv
  exact ⟨m,s,hm,h₁,h₂,fun H w => mass_small H Finset.sdiff_subset he (fun i hi => hv i hi H w)⟩

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
