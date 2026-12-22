module

public import ANNS.ChapterIII.DescentLimit

/-! # A local retraction from iterated gradient descent -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

variable {X : Type} [MetricSpace X] {a : X} {U : Set X} {ρ : X → ℝ} {T : X → X}

/-- Each neighborhood of a supports a retraction from a smaller neighborhood.
The latter need not be invariant under the retraction. -/
def LocalRetraction (A : Set X) (a : X) : Prop :=
  ∀ V ∈ 𝓝 a, ∃ W ∈ 𝓝 a, ∃ g : X → X,ContinuousOn g W ∧
    MapsTo g W (V ∩ A) ∧ EqOn g id (W ∩ A)

namespace Control

variable [CompleteSpace X] (h : Control a U ρ T)
include h

theorem retract (hu : U ∈ 𝓝 a) {A : Set X} (hA : ∀ x ∈ U,x ∈ A ↔ ρ x = 0) :
    LocalRetraction A a := by
  intro V hv
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hv)
  let W := U ∩ basin a ρ (r/2)
  have ha : a ∈ U := mem_of_mem_nhds hu
  have hw : W ∈ 𝓝 a := by
    apply inter_mem hu
    have hc : ContinuousAt (fun x => dist x a + ρ x) a :=
      (continuousAt_id.dist continuousAt_const).add (h.cont _ ha)
    exact hc (gt_mem_nhds (by simp [h.zero,hr] : dist a a + ρ a < r/2))
  have hh : closedBall a (r/2) ⊆ U := fun x hx =>
    (hi (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hr)))).1
  choose g hg hg' he hm using fun x (hx : x ∈ W) => h.limit hh hx.1 hx.2
  let G (x : X) := if hx : x ∈ W then g x hx else a
  have hwg (x : X) (hx : x ∈ W) : G x = g x hx := dite_eq_left hx
  refine ⟨W,hw,G,?_,?_,?_⟩
  · intro x hx
    have hc (n : ℕ) : ContinuousAt T^[n] x := by
      induction n with
      | zero => exact continuousAt_id
      | succ n ih =>
        rw [iterate_succ']
        exact (h.step _ (h.iterate hh hx.1 hx.2 n).1).comp ih
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hp := (h.cont _ (hg x hx)).tendsto.comp (hg' x hx)
    obtain ⟨n,hn⟩ := (hp.eventually (gt_mem_nhds (show ρ (g x hx) < ε/4 by
      rw [he x hx]; linarith))).exists
    change ρ (T^[n] x) < ε/4 at hn
    have hs : ContinuousAt (fun y => ρ (T^[n] y) + dist (T^[n] y) (T^[n] x)) x :=
      ((h.cont _ (h.iterate hh hx.1 hx.2 n).1).comp (hc n)).add ((hc n).dist continuousAt_const)
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hs (gt_mem_nhds
      (show ρ (T^[n] x) + dist (T^[n] x) (T^[n] x) < ε/2 by rw [dist_self];linarith)))
    refine ⟨δ,hδ,fun y hy hxy => ?_⟩
    have hk : ρ (T^[n] y) + dist (T^[n] y) (T^[n] x) < ε/2 := hb (mem_ball.mpr hxy)
    rw [hwg x hx,hwg y hy]
    linarith [dist_triangle (g y hy) (T^[n] y) (g x hx),
      dist_triangle (T^[n] y) (T^[n] x) (g x hx),dist_comm (T^[n] x) (g x hx),
      hm y hy n,hm x hx n]
  · intro x hx
    rw [hwg _ hx]
    have hb : dist x a + ρ x < r/2 := hx.2
    have hk : dist (g x hx) x ≤ ρ x := hm x hx 0
    have hv' : dist (g x hx) a < r := by linarith [dist_triangle (g x hx) x a]
    exact ⟨(hi (mem_ball.mpr hv')).2,(hA _ (hg x hx)).mpr (he x hx)⟩
  intro x hx
  rw [hwg _ hx.1]
  have hd : dist (g x hx.1) x ≤ ρ x := hm x hx.1 0
  rw [(hA _ hx.1.1).mp hx.2] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

end Control

end ANNS.ChapterIII.Descent
