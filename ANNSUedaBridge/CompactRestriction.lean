module

public import ANNSUedaBridge.NonseparatedLine

/-! # ANNS IV.2.27. Restriction on open sets and the action on germs. -/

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

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

namespace Functions
variable (h : V ≤ U)

def restrictMap (h : V ≤ U) : space U →L[ℂ] space V := by
  let ι : C(V,U) := ⟨Set.inclusion h,continuous_subtypeVal.subtype_mk _⟩
  let r := (ContinuousMap.compCLM ℂ ℂ ι).comp (space U).subtypeL
  refine r.codRestrict (space V) (fun f => ?_)
  apply (regular f).mono h |>.congr
  intro y hy
  exact (lift_val (r f) hy).trans (lift_val f.val (h hy)).symm

theorem restricted_value (f : space U) (hx : x ∈ V) :
    ev x hx (restrictMap h f) = ev x (h hx) f := rfl

theorem restricted_stalk (f : space U) (hx : x ∈ V) :
    stalk (restrictMap h f) x hx = stalk f x (h hx) := by
  apply eq_raw
  filter_upwards [V.isOpen.mem_nhds hx] with y hy
  exact (value _ hy).trans ((restricted_value h f hy).trans (value _ (h hy)).symm)

end Functions

end
end ANNS.ChapterIV.JetTopology
