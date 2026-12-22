module

public import ANNS.ChapterIII.PerezLocalZerosFinite
public import ANNS.ChapterIII.PerezFactorProduct

/-! # ANNS v1.2, III.3.27. Nonvanishing factor after all zeros on the compactum are removed -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open scoped ENat

variable {K : Set ℂ} {F : ℂ → ℂ}

def Zeros (K : Set ℂ) (F : ℂ → ℂ) (S : Finset ℂ) : Prop :=
  ∀ z, z ∈ S ↔ z ∈ K ∧ F z = 0

theorem zeros_exist (hk : IsCompact K) (ha : AnalyticOnNhd ℂ F K)
    (hn : ∀ x ∈ K, analyticOrderAt F x ≠ ⊤) : ∃ S, Zeros K F S := by
  let h := finite_zeros hk ha hn
  exact ⟨h.toFinset,fun z ↦ h.mem_toFinset⟩

theorem factor_on (ha : AnalyticOnNhd ℂ F K)
    (hn : ∀ x ∈ K, analyticOrderAt F x ≠ ⊤) {S : Finset ℂ} (hz : Zeros K F S) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g K ∧ (∀ x ∈ K, g x ≠ 0) ∧
      ∀ z, F z = (∏ x ∈ S, (z-x)^analyticOrderNatAt F x) * g z := by
  have hs (x) (hx : x ∈ S) := ((hz x).mp hx).1
  obtain ⟨g,ag,hg,eg⟩ := remove_product S (analyticOrderNatAt F) ha hs
    (fun x hx ↦ (Nat.cast_analyticOrderNatAt (hn x (hs x hx))).symm)
  refine ⟨g,ag,fun x hx h ↦ ?_,eg⟩
  have he : F x = 0 := by rw [eg,h,mul_zero]
  exact hg x ((hz x).mpr ⟨hx,he⟩) h

theorem unit_open {g : ℂ → ℂ} (ag : AnalyticOnNhd ℂ g K) (hg : ∀ x ∈ K, g x ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ AnalyticOnNhd ℂ g U ∧ ∀ x ∈ U, g x ≠ 0 := by
  let U := interior {x | AnalyticAt ℂ g x ∧ g x ≠ 0}
  refine ⟨U,isOpen_interior,?_,fun _ hx ↦ (interior_subset hx).1,fun _ hx ↦ (interior_subset hx).2⟩
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr ((ag x hx).eventually_analyticAt.and
    ((ag x hx).continuousAt.eventually_ne (hg x hx)))

end ANNS.ChapterIII.Dynamics.Perez.Periodic
