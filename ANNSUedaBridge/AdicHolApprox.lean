module

public import ANNSUedaBridge.AdicHolCommon

/-! # ANNS IV.2.20–24. Finite coefficients have a common domain, so the comparison has dense image -/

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

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

theorem one_domain (a : O c) :
    ∃ U : Opens ℂ, ∃ h : c ∈ U, a ∈ (toGerm h).range := by
  obtain ⟨f,t,rfl⟩ := represent a
  obtain ⟨B,b,h,k⟩ := mem_nhds_iff.mp t.eventually_analyticAt
  let D : Opens ℂ := ⟨B,h⟩
  have g : AnalyticOnNhd ℂ f D := fun _ v => b v
  exact ⟨D,k,sectionOf g,germ_section (U:=D) k g⟩

theorem finite_domain (a : PowerSeries (O c)) (n : ℕ) :
    ∃ U : Opens ℂ, ∃ h : c ∈ U, ∀ m < n, PowerSeries.coeff m a ∈ (toGerm h).range := by
  induction n with
  | zero => exact ⟨⊤,trivial,fun _ t => False.elim (Nat.not_lt_zero _ t)⟩
  | succ n ih =>
    obtain ⟨U,h,e⟩ := ih
    obtain ⟨V,t,b,q⟩ := one_domain (PowerSeries.coeff n a)
    refine ⟨U ⊓ V,⟨h,t⟩,?_⟩
    intro m i
    rcases Nat.lt_succ_iff_lt_or_eq.mp i with v|rfl
    · obtain ⟨d,r⟩ := e m v
      exact ⟨restrict inf_le_left d,(germ_restrict _ _ d).trans r⟩
    exact ⟨restrict inf_le_right b,(germ_restrict _ _ b).trans q⟩

def transverse (c : ℂ) : Ideal (PowerSeries (O c)) := Ideal.span {PowerSeries.X}

theorem approximate (n : ℕ) (a : PowerSeries (O c)) :
    ∃ x, compare c x - a ∈ transverse c ^ n := by
  obtain ⟨U,h,v⟩ := finite_domain a n
  choose f hf using v
  let p : ℕ → Hol U := fun m => if i : m < n then f m i else 0
  refine ⟨formal.germ U c h (PowerSeries.mk p),?_⟩
  rw [compare_germ,transverse,Ideal.span_singleton_pow,Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub,PowerSeries.coeff_map,PowerSeries.coeff_mk,show p m = _ from dite_eq_left hm,hf,sub_self]

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
