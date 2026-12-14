module

public import ANNS.ChapterI.CousinPullback

/-! # I.8.42. Fiber identifications over a map, locally constant in parallel frames. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology


namespace ANNS.FlatMaps

open CousinData
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 65536
variable {ι κ M N G : Type*} [TopologicalSpace M] [TopologicalSpace N] [Group G] [TopologicalSpace G]
    {c : Cocycle ι M G} {d : Cocycle κ N G} {f : N → M}


def change (c : Cocycle ι M G) (d : Cocycle κ N G) (f : N → M) (w : N → G)
    (i : ι) (j : κ) (y : N) :=
  d.transition j (d.cover y).choose y * w y * c.transition (c.cover (f y)).choose i (f y)

/-- Coefficients at f(y) map to coefficients at y. We always use this contravariant
direction, including when inverse path transport is used. -/
structure Along (c : Cocycle ι M G) (d : Cocycle κ N G) (f : N → M) where
  val : N → G
  parallel : ∀ i j y, f y ∈ c.U i → y ∈ d.U j →
    ∀ᶠ z in 𝓝 y, change c d f val i j z=change c d f val i j y

variable (c)

theorem transition_constant (hc : c.IsFlat) (i j : ι) {x : M} (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    ∀ᶠ z in 𝓝 x,c.transition i j z=c.transition i j x := by
  have h : x ∈ c.U i ∩ c.U j := ⟨hi,hj⟩
  rw [← map_nhds_subtypeVal_eq_nhds h (((c.isOpen_U i).inter (c.isOpen_U j)).mem_nhds h)]
  exact (hc i j).eventually_eq ⟨x,h⟩

def canonical (hc : c.IsFlat) (f : C(N,M)) : Along c (c.pullback f) f where
  val _ := 1
  parallel i j y hi hj := by
    have h (z : N) (hz : f z ∈ c.U i) (hz' : f z ∈ c.U j) :
        change c (c.pullback f) f (fun _ ↦ 1) i j z=c.transition j i (f z) := by
      unfold change
      rw [mul_one]
      exact c.cocycle _ _ _ _ hz' (c.cover _).choose_spec hz
    rw [h y hi hj]
    filter_upwards [(f.continuous.tendsto y).eventually (transition_constant c hc j i hj hi),
      (f.continuous.tendsto y).eventually ((c.isOpen_U i).eventually_mem hi),
      (f.continuous.tendsto y).eventually ((c.isOpen_U j).eventually_mem hj)] with z hz h₁ h₂
    exact (h z h₁ h₂).trans hz

end ANNS.FlatMaps
