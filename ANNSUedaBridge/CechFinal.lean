module

public import ANNS.ChapterII.CompactFrechetLimit

/-! # ANNS IV.2.27. The final locally convex topology from Čech cocycles. -/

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

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ι : Type*}
    {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    [∀ i, TopologicalSpace (G i)] (r : ∀ i,G i →ₗ[ℂ] E)

/-- IV.1.39 in a presentation by linear maps, as in II.3.118.
No separated quotient is taken. -/
def tests : {p : Seminorm ℂ E // ∀ i, Continuous (p.comp (r i))} → Seminorm ℂ E :=
  Subtype.val

@[instance_reducible] def finalTopology : TopologicalSpace E :=
  (SeminormFamily.moduleFilterBasis (tests r)).topology

section WithTopology

local notation "τ" => finalTopology r

theorem defines : let _ : TopologicalSpace E := τ; WithSeminorms (tests r) := by
  let _ : TopologicalSpace E := τ
  exact ⟨rfl⟩

theorem additive : let _ : TopologicalSpace E := τ; IsTopologicalAddGroup E := by
  let _ : TopologicalSpace E := τ
  exact (defines r).isTopologicalAddGroup

theorem polynormable : let _ : TopologicalSpace E := τ; PolynormableSpace ℂ E := by
  let _ : TopologicalSpace E := τ
  exact (defines r).toPolynormableSpace

variable [∀ i, IsTopologicalAddGroup (G i)]

theorem continuous_leg (i : ι) : let _ : TopologicalSpace E := τ; Continuous (r i) := by
  let _ : TopologicalSpace E := τ
  exact (defines r).continuous_of_continuous_comp _ (fun p => p.property i)

theorem final_iff {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] (f : E →ₗ[ℂ] F) :
    let _ : TopologicalSpace E := τ; Continuous f ↔ ∀ i, Continuous (f.comp (r i)) := by
  let _ : TopologicalSpace E := τ
  refine ⟨fun h i => h.comp (continuous_leg r i),fun h => ?_⟩
  let q := PolynormableSpace.withSeminorms ℂ F
  apply q.continuous_of_continuous_comp
  intro p
  exact (defines r).continuous_seminorm
    ⟨p.val.comp f,fun i => (q.continuous_seminorm p).comp (h i)⟩

end WithTopology

end
end ANNS.ChapterIV.JetTopology
