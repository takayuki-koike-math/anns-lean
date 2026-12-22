module

public import ANNSUedaBridge.AdicPlaneDense
public import ANNS.ChapterIII.ComplexLineAtlas
public import ANNS.ChapterIII.GlobalEquations

/-! # ANNS IV.2.20. The affine complex plane and the coherent principal ideal of its zero section -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

abbrev E := ℂ × ℂ
abbrev xy := (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).symm

def atlas : Atlas E where
  chart _ := ⟨2,xy.toHomeomorph.toOpenPartialHomeomorph⟩
  mem _ := mem_univ _
  transition _ _ _ hx _ := Chart.identity hx

abbrev R := atlas.object

theorem good {f : E → ℂ} {x : E} : atlas.Good f x ↔ AnalyticAt ℂ f x := by
  constructor
  · intro h
    have t : AnalyticAt ℂ (f ∘ xy.symm) (xy x) := h
    have g := t.comp (xy.analyticAt x)
    simpa only [Function.comp_assoc,ContinuousLinearEquiv.symm_comp_self,Function.comp_id] using g
  intro h
  change AnalyticAt ℂ (f ∘ xy.symm) (xy x)
  exact h.comp_of_eq (xy.symm.analyticAt _) (xy.symm_apply_apply _)

theorem complex : IsComplexSpace R := example_2_31_i atlas.manifold

def globalW : atlas.Ring ⊤ :=
  atlas.ofGood ⊤ Prod.snd fun x _ => good.mpr ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)

def J : DefiningIdeal R := DefiningIdeal.generated (R:=R) (fun _ : Fin 1 => globalW)

theorem coherent : J.IsCoherent := DefiningIdeal.generated_coherent _ complex.coherent

theorem support (p : E) : p ∈ J.support ↔ p.2 = 0 := by
  rw [J,DefiningIdeal.generated_support]
  have t : R.value (U:=⊤) ⟨p,trivial⟩ globalW = p.2 :=
    Atlas.value globalW ⟨p,trivial⟩
  exact ⟨fun h => t.symm.trans (h 0),fun h _ => t.trans h⟩

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
