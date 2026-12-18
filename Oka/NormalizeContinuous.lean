module

public import Oka.NormalizeDescend

/-! Lift continuous germs from the dense regular preimage by weak extension on one sheet. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {b c : Branch A → ℂ}

theorem agree_at (a : Atlas A) (hb : ContinuousAt b w) (hc : ContinuousAt c w)
    (e : b =ᶠ[𝓝[main A] w] c) : b w = c w := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (main_dense a w)
  exact tendsto_nhds_unique ((hb.mono_left nhdsWithin_le_nhds).congr' e)
    (hc.mono_left nhdsWithin_le_nhds)

theorem agree_near (a : Atlas A) (hb : ∀ᶠ z in 𝓝 w, ContinuousAt b z)
    (hc : ∀ᶠ z in 𝓝 w, ContinuousAt c z) (e : b =ᶠ[𝓝[main A] w] c) :
    b =ᶠ[𝓝 w] c := by
  filter_upwards [hb,hc,(eventually_nhdsWithin_iff.mp e).eventually_nhds] with z b' c' h
  exact agree_at a b' c' (eventually_nhdsWithin_iff.mpr h)

theorem BoundedHol.hol [T2Space X] (a : Atlas A) (h : BoundedHol A w b)
    (hb : ∀ᶠ z in 𝓝 w, ContinuousAt b z) : Hol (functions A) w b := by
  obtain ⟨c,k,e⟩ := h.extend a
  exact k.congr (agree_near a hb (k.near.mono fun _ t => t.continuousAt) e).symm

theorem hol_of_main [T2Space X] (a : Atlas A)
    (h : ∀ᶠ z in 𝓝 w, z ∈ main A → Hol (functions A) z b)
    (hb : ∀ᶠ z in 𝓝 w, ContinuousAt b z) : Hol (functions A) w b := by
  refine BoundedHol.hol a ⟨‖b w‖ + 1,add_nonneg (norm_nonneg _) zero_le_one,?_⟩ hb
  have e := hb.self_of_nhds.norm.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h,e] with z hz ht hr
  exact ⟨hz hr,le_of_lt ht⟩
end Oka.Grauert.Normalize
