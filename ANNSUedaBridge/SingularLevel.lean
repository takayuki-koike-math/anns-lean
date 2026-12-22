module

public import ANNSUedaBridge.SingularNeighborhood

/-! # ANNS III.3.11. Using the endpoint of a rational level of the translation number. -/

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

theorem angle_mono : Monotone angle := by
  intro s t h
  apply translationNumber_mono
  intro x
  change wave s x ≤ wave t x
  unfold wave
  gcongr

theorem onto (hc : Continuous angle) : Surjective angle := by
  intro x
  let c := 1/(4*Real.pi)
  have p : 0 < c := by unfold c; positivity
  have l : angle (x-c) ≤ x := by
    apply translationNumber_le_of_le_add
    intro z
    change wave (x-c) z ≤ z+x
    have h : Real.sin (2*Real.pi*z) / (4*Real.pi) ≤ c :=
      div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)
    unfold wave
    linarith
  have u : x ≤ angle (x+c) := by
    apply le_translationNumber_of_add_le
    intro z
    change z+x ≤ wave (x+c) z
    have h : -c ≤ Real.sin (2*Real.pi*z) / (4*Real.pi) := by
      unfold c
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (Real.neg_one_le_sin _) (by positivity)
    unfold wave
    linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show x-c ≤ x+c by linarith)
    hc.continuousOn (show x ∈ Icc _ _ from ⟨l,u⟩)
  exact ⟨t,ht⟩

theorem last_at_level (hc : Continuous angle) (x : ℝ) :
    ∃ t, angle t = x ∧ ∀ s > t, x < angle s := by
  obtain ⟨a,ha⟩ := onto hc x
  obtain ⟨b,hb⟩ := onto hc (x+1)
  have e : a < b := angle_mono.reflect_lt (by linarith)
  have k : IsCompact (Icc a b ∩ angle ⁻¹' {x}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t,ht,hm⟩ := k.exists_isMaxOn ⟨a,⟨le_rfl,e.le⟩,ha⟩ continuousOn_id
  have w : angle t = x := ht.2
  refine ⟨t,w,fun s hs => lt_of_le_of_ne (w.symm.le.trans (angle_mono hs.le)) ?_⟩
  intro j
  have u : s < b := angle_mono.reflect_lt (by linarith)
  exact hs.not_ge (hm (show s ∈ Icc a b ∩ angle ⁻¹' {x} from
    ⟨⟨ht.1.1.trans hs.le,u.le⟩,j.symm⟩))

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
