module

public import Oka.CutScalarSpace

/-! An additive operator into analytic functions is continuous if every evaluation is continuous, even for a nonseparable Banach source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cut Cut.Charts
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
variable {p : X}
open scoped Cut.Charts

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def banach (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [SeparableSpace B] : Cut.Space B where
  real := inferInstance
  metric := inferInstance
  iso := inferInstance
  add := inferInstance
  scalar := inferInstance
  complete := inferInstance
  separable := inferInstance

theorem by_values [Context A] (f : E →+ Coeff A.R U)
    (h : ∀ p : U, Continuous (fun x => A.ev p (f x))) : Continuous f := by
  apply continuous_iff_seqContinuous.mpr
  intro x z t
  let v := fun i => x i - z
  let L := Submodule.span ℝ (Set.range v)
  let P := L.topologicalClosure
  have k : TopologicalSpace.IsSeparable (L : Set E) :=
    (Set.countable_range v).isSeparable.span
  let _ : SeparableSpace P := k.closure.separableSpace
  let _ : CompleteSpace P := L.isClosed_topologicalClosure.isComplete.completeSpace_coe
  let u : ℕ → P := fun i => ⟨v i,L.le_topologicalClosure
    (Submodule.subset_span (Set.mem_range_self i))⟩
  have l : Tendsto u atTop (𝓝 0) :=
    tendsto_subtype_rng.mpr (tendsto_sub_nhds_zero_iff.mpr t)
  let g := f.comp P.subtype.toAddMonoidHom
  have c : Continuous g := test_cont (banach P) g
    (fun p => (h p).comp continuous_subtypeVal)
  have w := (c.tendsto 0).comp l
  rw [map_zero] at w
  apply tendsto_sub_nhds_zero_iff.mp
  simpa only [Function.comp_def,map_sub] using
    (show Tendsto (fun i => f (x i - z)) atTop (𝓝 0) from w)
end Oka.Grauert.Forster
