module

public import ANNSUeda.GaugeSystem

/-! # ANNS IV.8.13. Extension of the comparison from a prepared cover. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


namespace Prepared

variable {J K : Type} [T2Space X] [Fintype J]
    (P : Main.PreparedCover (ℂ × ℂ) X J (Fin 1)) {Ω : Set X}

theorem locally (j k : J) : IsLocallyConstant (P.T j k) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  obtain ⟨U,ho,hp,h⟩ := P.hT.locally_constant j k p
  filter_upwards [continuous_subtypeVal.continuousAt (ho.mem_nhds hp)] with q hq
  exact h q hq

structure ExtensionData where
  V : J → Set X
  ho : ∀ j,IsOpen (V j)
  sub : ∀ j,V j ⊆ P.V j
  covers : P.Z ⊆ ⋃ j,V j
  T : J → J → X → Matrix (Fin 1) (Fin 1) ℂ
  locally_constant : ∀ i j,IsLocallyConstant (fun x : ↥(V i ∩ V j) => T i j x)
  range : ∀ i j x,x ∈ V i ∩ V j → T i j x ∈ Set.range (P.T i j)
  agrees : ∀ (i j : J) (p : StalkOverlapPoints P.Z P.V i j),
    (p : X) ∈ V i ∩ V j → T i j p = P.T i j p
  cocycle : ∀ i j k x,x ∈ V i ∩ V j ∩ V k → T i j x * T j k x = T i k x

/-- Use the extension of locally constant transitions with the zero
vector to avoid requiring any analytic linearization at this step. -/
theorem extension : Nonempty (ExtensionData P) := by
  obtain ⟨V,T,ho,hs,hc,hl,hr,he,_,_,ht⟩ :=
    finite_cover_coherent_locally_constant_transitions P.Z P.hZ P.V P.hV P.hZcover P.T
      (locally P) P.hTdiag
      (fun i j k x h => P.hT.cocycle i j k ⟨x,h.1⟩ h.2.1.1 h.2.1.2 h.2.2)
      (fun _ _ => 0) (fun _ _ _ => Eventually.of_forall fun _ => (Matrix.mulVec_zero _).symm)
  exact ⟨V,ho,hs,hc,T,hl,hr,he,ht⟩

end Prepared

end
end ANNS.ChapterIV.SmoothCurve
