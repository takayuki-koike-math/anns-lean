module

public import ANNSUedaBridge.FiberDilation
public import ANNSUedaBridge.ContinuousRefinement

/-! # ANNS IV.3.3. One fixed smaller covering for the entire expansion. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Metric Homogeneous
open scoped ContDiff Manifold
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    {C : Set X} {U V : Opens X} {x : X} {n : ℕ}

namespace Dilation
variable (d : Dilation C)

/-- All the dilates up to radius two must stay in U. -/
def tube (U : Opens X) : Opens X := by
  refine ⟨{x | ∀ t ∈ closedBall (0:ℂ) 2,d.act t x ∈ U},isOpen_iff_mem_nhds.mpr ?_⟩
  intro x hx
  have h : closedBall (0:ℂ) 2 ×ˢ ({x} : Set X) ⊆ uncurry d.act ⁻¹' U := by
    rintro ⟨t,y⟩ ⟨ht,rfl : y = x⟩
    exact hx t ht
  obtain ⟨R,T,_,ht,hr,hy,he⟩ := generalized_tube_lemma
    (isCompact_closedBall (0:ℂ) 2) isCompact_singleton (U.isOpen.preimage d.hol.continuous) h
  filter_upwards [ht.mem_nhds (hy (mem_singleton _))] with y hty
  exact fun t htr => he (show (t,y) ∈ R ×ˢ T from ⟨hr htr,hty⟩)

theorem sweep (h : x ∈ d.tube U) {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 2) :
    d.act t x ∈ U := h t ht

theorem tube_le (U : Opens X) : d.tube U ≤ U := by
  intro x hx
  simpa only [d.one] using d.sweep (x := x) (U := U) hx
    (by norm_num [mem_closedBall] : (1:ℂ) ∈ closedBall (0:ℂ) 2)

theorem center_mem (h : x ∈ d.tube U) : d.act 0 x ∈ U :=
  d.sweep h (mem_closedBall_self (by norm_num))

theorem trace (hx : x ∈ C) : x ∈ d.tube U ↔ x ∈ U :=
  ⟨fun h => d.tube_le _ h,fun h t _ => (d.fixed t x hx).symm ▸ h⟩

def shrink (D : Panels C) : Panels C where
  size := D.size
  patch i := d.tube (D.patch i)
  small i := Panels.countable_sub (d.tube_le _) (D.small i)
  covers x hx := by
    obtain ⟨i,hi⟩ := D.covers x hx
    exact ⟨i,(d.trace hx).mpr hi⟩

def refines (D : Panels C) : Panels.Refines (d.shrink D) D :=
  ⟨id,fun _ => d.tube_le _⟩

theorem pair_tube (U V : Opens X) : d.tube U ⊓ d.tube V ≤ d.tube (U ⊓ V) :=
  fun _ h _ ht => ⟨d.sweep h.1 ht,d.sweep h.2 ht⟩

end Dilation
end
end ANNS.ChapterIV.JetTopology
