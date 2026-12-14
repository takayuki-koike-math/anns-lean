module

public import ANNS.ChapterI.MonoEquiv

/-! # A simply transitive covering monodromy implies a simply connected total space
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open AlgebraicTopology Path.Homotopic.Quotient
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
  {p : E → X} (hp : IsCoveringMap p) {b : X} (z : ↥(p ⁻¹' {b}))

theorem all_endpoints [PathConnectedSpace X]
    (h : Bijective (fun a : Paths b b ↦ hp.monodromy a z)) (x : X) :
    Bijective (fun a : Paths b x ↦ hp.monodromy a z) := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b x)
  constructor
  · intro a a' he
    change hp.monodromy a z = hp.monodromy a' z at he
    have ht : a.trans p.symm = a'.trans p.symm := h.1 (by
      change hp.monodromy _ z = hp.monodromy _ z
      rw [hp.monodromy_trans_apply,hp.monodromy_trans_apply,he])
    have h' := congrArg (fun v ↦ v.trans p) ht
    simpa only [trans_assoc,symm_trans,trans_refl] using h'
  · intro e
    obtain ⟨a,ha⟩ := h.2 (hp.monodromy p.symm e)
    refine ⟨a.trans p,?_⟩
    change hp.monodromy a z = _ at ha
    change hp.monodromy (a.trans p) z = _
    rw [hp.monodromy_trans_apply,ha,← hp.monodromy_trans_apply,symm_trans,hp.monodromy_refl]
    rfl

theorem simplyConnected_of_bijective [PathConnectedSpace X]
    (h : Bijective (fun a : Paths b b ↦ hp.monodromy a z)) : SimplyConnectedSpace E := by
  rcases z with ⟨z,hz⟩
  change p z = b at hz
  subst b
  let z₀ : ↥(p ⁻¹' {p z}) := ⟨z,rfl⟩
  have ho := all_endpoints hp z₀ h
  have hn (e : E) : Nonempty (Paths z e) := by
    obtain ⟨a,ha⟩ := (ho (p e)).2 ⟨e,rfl⟩
    have h' := hp.liftPathQuotient a z₀
    change hp.monodromy a z₀ = _ at ha
    rw [ha] at h'
    exact ⟨h'⟩
  have hu (e : E) (u v : Paths z e) : u = v := by
    apply hp.injective_path_homotopic_map
    apply (ho (p e)).1
    exact (hp.monodromy_map u).trans (hp.monodromy_map v).symm
  apply (simply_connected_iff_unique_homotopic E).mpr
  refine ⟨⟨z⟩,?_⟩
  intro u v
  obtain ⟨a⟩ := hn u
  obtain ⟨b⟩ := hn v
  refine ⟨⟨⟨a.symm.trans b⟩,fun w ↦ ?_⟩⟩
  change w = a.symm.trans b
  rw [← hu v (a.trans w) b,← trans_assoc,symm_trans,refl_trans]

end ANNS.CousinData.Flat
