module

public import ANNSUedaBridge.SemipositiveBlend

/-! # ANNS V.2.1. Local calculus for smooth semipositive weights. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)

/-- A smooth, real-valued plurisubharmonic potential, using holomorphic
discs in the specified manifold model. -/
structure Potential (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (U : Set X) (f : X → ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ f U
  psh : On E U (Plane.ofReal f)

namespace Potential

theorem continuous (h : Potential E U u) : ContinuousOn u U := h.smooth.continuousOn

theorem const (c : ℝ) : Potential E U (fun _ => c) :=
  ⟨contMDiffOn_const,On.constant _⟩

theorem mono (h : Potential E U u) (i : V ⊆ U) : Potential E V u :=
  ⟨h.smooth.mono i,h.psh.mono i⟩

theorem local_of_eq (h : ∀ x ∈ U, ∃ (V : Set X) (v : X → ℝ),
    IsOpen V ∧ x ∈ V ∧ Potential E V v ∧ EqOn u v V) : Potential E U u := by
  constructor
  · intro x hx
    obtain ⟨V,v,ho,hx',hv,e⟩ := h x hx
    exact ((hv.smooth.contMDiffAt (ho.mem_nhds hx')).congr_of_eventuallyEq
      (e.eventuallyEq_of_mem (ho.mem_nhds hx'))).contMDiffWithinAt
  apply On.local_of_eq
  intro x hx
  obtain ⟨V,v,ho,hx',hv,e⟩ := h x hx
  exact ⟨V,_,ho,hx',hv.psh,fun y hy => congrArg (fun r : ℝ => (r : WithBot ℝ)) (e hy)⟩

theorem add (h : Potential E U u) (k : Potential E U v) :
    Potential E U (fun x => u x + v x) := by
  refine ⟨h.smooth.add k.smooth,?_⟩
  have e : Plane.ofReal (fun x => u x + v x) = Plane.ofReal u + Plane.ofReal v :=
    funext fun _ => WithBot.coe_add _ _
  rw [e]
  exact h.psh.add k.psh

theorem cap (h : Potential E U u) (c : ℝ) : Potential E U (DiscWeights.cap u c) :=
  ⟨(Cartan.Smoothing.kernelOne.contDiff_regularized.comp
    (contDiff_id.prodMk (contDiff_const (c := c)))).contMDiff.comp_contMDiffOn h.smooth,h.psh.cap h.continuous c⟩

end Potential

end
end ANNS.ChapterV.DiscWeights
