module

public import ANNSUedaBridge.PanelKernel

/-! # ANNS IV.2.27. The restriction of each Čech family to each jet is continuous. -/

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

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable (D : Panels C)

variable [T2Space X]
theorem continuous_toJet (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (n : ℕ)
    [TopologicalSpace (jets C n).HOne] [IsTopologicalAddGroup (jets C n).HOne]
    [ContinuousSMul ℂ (jets C n).HOne] : Continuous (D.toJet n) := by
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  let _ := Center.reduced_finiteHOne hr hc n
  exact D.criterion (ι := D.Selection A) (D.toJet n) (fun s => s.solutions n)
    (fun s => s.presented n) (D.kernel_iff A hc (Center.no_interior hr) n)

/-- Matrix coordinates avoid any prior choice of topology on the finite jet group. -/
def coordinates (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (n : ℕ) :
    (jets C n).HOne ≃ₗ[ℂ] (Fin (Module.finrank ℂ (jets C n).HOne) → ℂ) :=
  let _ := Center.reduced_finiteHOne hr hc n
  (Module.finBasis ℂ (jets C n).HOne).equivFun

theorem continuous_coordinates (hr : ReducedAnalyticCurve C) (hc : IsCompact C) (n : ℕ) :
    Continuous ((coordinates hr hc n).toLinearMap.comp (D.toJet n)) := by
  let A := classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier
  refine D.criterion (ι := D.Selection A) _ (fun s => s.solutions n)
    (fun s => s.presented n) (fun u => ?_)
  exact (map_eq_zero_iff (coordinates hr hc n) (coordinates hr hc n).injective).trans
    (D.kernel_iff A hc (Center.no_interior hr) n u)

end Panels

end
end ANNS.ChapterIV.JetTopology
