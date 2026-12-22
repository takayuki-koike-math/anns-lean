module

public import ANNS.ChapterIII.SerreDensityContinuous

/-! # ANNS III.2.132. Uniform control on each compact set by the closed graph theorem -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
variable {k l : ℕ} {K : Set X}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open Dolbeault ANNS.NonnegativeCohomology

open FormTopology
variable (C : Cover P)

variable (w : Q.Form ⊤ k l) (p q : ℕ) (M : Compacts X)

def compactDensity : C.Global p q →ₗ[ℂ] ContinuousMap ↥M ℂ where
  toFun v := ⟨fun x ↦ Hodge.value g (B.wedge w (C.readForm p q v)) x.val,
    (Hodge.value_continuous g _).comp continuous_subtypeVal⟩
  map_add' v v' := by
    apply ContinuousMap.ext
    intro y
    rw [map_add]
    exact B.density_add_right g w _ _ y.val trivial
  map_smul' z v := by
    apply ContinuousMap.ext
    intro y
    rw [map_smul]
    exact B.density_smul_right g w _ z y.val trivial

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem compactDensity_continuous : Continuous (B.compactDensity g C w p q M) := by
  let f := B.compactDensity g C w p q M
  apply ANNS.FrechetClosedGraph.continuous_of_graph_closed (f.restrictScalars ℝ)
  have he : ((f.restrictScalars ℝ).graph : Set (C.Global p q × ContinuousMap ↥M ℂ)) =
      {a | ∀ y : M, a.2 y = f a.1 y} := by
    ext a
    change a.2 = f a.1 ↔ _
    exact ContinuousMap.ext_iff
  rw [he,ofPred_forall]
  exact isClosed_iInter fun y ↦ isClosed_eq (show Continuous (fun a : C.Global p q × ContinuousMap ↥M ℂ ↦ a.2 y) by fun_prop)
    ((B.density_continuous g C w p q y.val).comp continuous_fst)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
