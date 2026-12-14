module

public import ANNS.ChapterI.SmoothingTimes

/-! # I.8.12. Locally finite changes stabilize as germs uniformly in the time variable. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

variable {ι : Type*} {K : ι → Set M} {j : ι → ℕ}

omit [TopologicalSpace N] in
theorem stabilizes (hf : LocallyFinite K)
    (H : ℕ → unitInterval × M → N)
    (ho : ∀ n x,(∀ i,j i=n → x ∉ K i) → ∀ t,H (n+1) (t,x)=H n (t,x)) :
    ∃ L : unitInterval × M → N,∀ x, ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 x, ∀ t,L (t,y)=H n (t,y) := by
  have h (x : M) : ∃ k : ℕ, ∀ᶠ y in 𝓝 x,∀ n ≥ k,∀ t,H n (t,y)=H k (t,y) := by
    obtain ⟨U,hU,hfin⟩ := hf x
    obtain ⟨k,hk⟩ := (hfin.image j).bddAbove
    refine ⟨k+1,?_⟩
    filter_upwards [hU] with y hy
    intro n hn t
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      refine (ho n y ?_ t).trans ih
      rintro i rfl h
      exact (not_le.mpr hn) (hk ⟨i,⟨y,h,hy⟩,rfl⟩)
  choose k hk using h
  refine ⟨fun z ↦ H (k z.2) z,fun x ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (k x)] with n hn
  filter_upwards [hk x] with y hy
  intro t
  let m := max (k y) n
  exact ((hk y).self_of_nhds m (le_max_left _ _) t).symm.trans
    ((hy m (hn.trans (le_max_right _ _)) t).trans (hy n hn t).symm)

theorem limit_continuous {H : ℕ → unitInterval × M → N} {L : unitInterval × M → N}
    (hc : ∀ n,Continuous (H n))
    (he : ∀ x, ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 x, ∀ t,L (t,y)=H n (t,y)) : Continuous L := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  obtain ⟨n,hn⟩ := (he x).exists
  apply (hc n).continuousAt.congr
  filter_upwards [(continuous_snd.tendsto (t,x)).eventually hn] with z hz
  exact (hz z.1).symm

end ANNS.RelativeSmoothing
