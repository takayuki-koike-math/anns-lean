module

public import ANNSUedaBridge.RadialKernel

/-! # ANNS IV.6.14. The natural topology can be tested directly on ordered scalar cocycles. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

open scoped Manifold ContDiff
variable [Finite P.I]

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer
open scoped Panels Functions
variable [ChartedSpace (ℂ × ℂ) (Total V)]
  [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ (Total V)]
  (e : SurfaceMatch P.total)

variable [CompactSpace X] (hr : ReducedAnalyticCurve (center V))

include e h l in
theorem germ_onto (y : (convergent (center V)).HOne) :
    ∃ n v, toGerm P e n v = y := by
  obtain ⟨n,v,rfl⟩ := generates P h l e y
  refine ⟨n,(compare P e n).symm v,?_⟩
  change (panels P n).toGerm (compare P e n _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [CompactSpace X] in
theorem toGerm_continuous (n : ℕ) :
    let _ := Families.natural (center V)
    Continuous (toGerm P e n) := by
  let _ := Families.natural (center V)
  exact (Families.continuous_map (id : Panels (center V) → Panels (center V))
    (panels P n)).comp (compare P e n).continuous

include hr h l in
theorem final_criterion {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [PolynormableSpace ℂ F] (t : (convergent (center V)).HOne →ₗ[ℂ] F)
    (ht : ∀ n, Continuous (t.comp (toGerm P e n))) :
    let _ := Families.natural (center V)
    Continuous t := by
  dsimp only
  rw [← natural_topology P h l e hr]
  apply (Families.continuous_iff (panels P) t).mpr
  intro n
  apply ((ht n).comp (compare P e n).symm.continuous).congr
  intro x
  change t ((panels P n).toGerm (compare P e n ((compare P e n).symm x))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

end LinearTube
end
end ANNS.ChapterIV.JetTopology
