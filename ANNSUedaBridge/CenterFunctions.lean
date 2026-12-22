module

public import ANNSUedaBridge.CenterEvaluation

/-! # ANNS IV.6.13. Realize the existing reduced jet sheaf in Oka's analytic category. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


theorem value_continuous (u : S U 0) : Continuous (fun p : U => value p u) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨r⟩ := u.exists_nearRepresentative p
  have h : Continuous (fun q : U => q.val.val) := continuous_subtypeVal.comp continuous_subtypeVal
  have ho := r.isOpen.mem_nhds r.point_mem
  refine ((r.holomorphic.continuousOn.continuousAt ho).comp (f := fun q : U => q.val.val) (h.continuousAt (x := p))).congr ?_
  filter_upwards [(h.continuousAt (x := p)).preimage_mem_nhds ho] with q hq
  exact value_near u p r q hq

/-- Oka's functions on the reduced center, using the existing ring sheaf of 0-jets. -/
def functions (C : Set X) : Oka.Stein.Functions C where
  R := Ueda.Formal.ringSheaf (E := ℂ × ℂ) C 0
  ev p := value p
  res _ _ _ := rfl
  ext h := value_ext h
  cont := value_continuous

end Center

end
end ANNS.ChapterIV.SmoothCurve
