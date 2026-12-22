module

public import ANNS.ChapterIII.NadelVanishing

/-! # ANNS III.2.135. A direct test by increasing smooth metrics, without an external regularization theorem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge


open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    (L : HolBundle.Object A 1) {σ : L.data.SingularMetric} {ρ η : X → ℝ}
    (hg : g.Kahler) (hρ : Fundamental.Metric.PshExhaustion A ρ)
    (hc : Continuous η) (hp : ∀ x,0 < η x) 
    {a : ℕ → L.data.Metric}

include hg hρ hc hp

/-- A common positive lower bound suffices for all moving poles used in
the application to Kodaira embedding. No assumption on the limiting
distributional curvature is required. -/
theorem theorem_2_135_monotone (ha : IncreasesTo g a σ)
    (hk : ∀ j,SmoothCurvatureLower g (a j) η) :
    Cartan.PositiveVanishing
      ((Modules.tensor (σ.multiplier g).asModule).obj (Tangent.omegaWith b n L)) := by
  have hs := Multiplier.lower_of_monotone g hc (fun x => (hp x).le) ha hk
  apply theorem_2_135 g L hg hρ hc hp hs
  intro _ _ _ _ _
  refine ⟨a,fun _ _ => 0,ha,⟨fun _ => continuous_const,fun _ _ => le_rfl,
    ⟨fun _ => 0,continuous_const,fun _ _ => le_rfl⟩,ae_of_all _ fun _ => tendsto_const_nhds⟩,?_⟩
  intro j
  convert hk j using 1
  funext x
  simp


end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
