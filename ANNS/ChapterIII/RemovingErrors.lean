module

public import ANNS.ChapterIII.VaryingMetricEstimate
public import ANNS.ChapterIII.MaximalTestRange

/-! # ANNS III.2.113. Removal of curvature errors followed by removal of the small-gradient cutoffs -/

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
open L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart

variable {g h} {u : L2Forms g h p (q+1)} {a : ℕ → P.Metric}
    {ρ m : X → ℝ} {w : ℕ → X → ℝ} (B : CommonEstimate g h u a ρ m w)

include B in
theorem CommonEstimate.remove_defect (hg : g.Kahler) (hc : g.Complete)
    (E : Exhaustion g P) (j : ℕ) (v : Tests P p (q+1)) :
    ‖⟪embed g h p (q+1) v,u⟫_ℂ‖ ≤ allowance (∫ x,ρ x ∂dV g) (tailMass g E m j)
      (radius j) ‖embed g h p (q+1) v‖ 0 ‖embed g h p q (testB g h p q v)‖ 0 := by
  obtain ⟨W,hW,hb⟩ := B.errors.bound
  obtain ⟨M,hm⟩ := localized_bound B.errors.continuous B.errors.nonneg hW hb (E.terms j)
  choose z hz using fun i ↦ exists_projects g (B.below i) v
  have hl := projection_error g B.mono hz hm (by
    filter_upwards [B.errors.zero] with x hx
    simpa only [localized,mul_zero] using
      (tendsto_const_nhds (x := (E.terms j).val x ^ 2)).mul hx)
  have hr := (tendsto_const_nhds (x := (2 : ℝ))).mul hl
  rw [mul_zero] at hr
  exact ge_of_tendsto (allowance_limit tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hr)
    (Eventually.of_forall fun i ↦ B.test_bound hg hc E j i (hm i) (hz i))

include B in
theorem CommonEstimate.remove_cutoff (hg : g.Kahler) (hc : g.Complete)
    (v : Tests P p (q+1)) :
    ‖⟪embed g h p (q+1) v,u⟫_ℂ‖ ^ 2 ≤ (∫ x,ρ x ∂dV g) *
      ‖embed g h p q (testB g h p q v)‖ ^ 2 := by
  obtain ⟨E⟩ := exhaustion g P hc
  have ht := tail_mass_zero g E (B.charge 0).mass (B.charge 0).positive
  have hr := allowance_limit (C := ∫ x,ρ x ∂dV g) ht radius_zero
    (tendsto_const_nhds (x := ‖embed g h p (q+1) v‖)) (tendsto_const_nhds (x := 0))
    (tendsto_const_nhds (x := ‖embed g h p q (testB g h p q v)‖))
    (tendsto_const_nhds (x := 0))
  rw [allowance_zero] at hr
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg (integral_nonneg (B.charge 0).nonneg)
    (sq_nonneg _))).mp (ge_of_tendsto hr
      (Eventually.of_forall fun j ↦ B.remove_defect hg hc E j v))

include B in
theorem CommonEstimate.solve (hg : g.Kahler) (hc : g.Complete) :
    ∃ f,(f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ ∫ x,ρ x ∂dV g :=
  maximal_test_range (dolbeaultPair g h p q) (embed_dense g h p q)
    (embed_dense g h p (q+1)) (integral_nonneg (B.charge 0).nonneg)
    (B.remove_cutoff hg hc)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
