module

public import ANNS.ChapterIII.SiuChartDensity
public import ANNS.ChapterIII.AnalyticIn

/-! # ANNS III.2.103. Siu analyticity for plurisubharmonic functions on arbitrary Euclidean open sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open Set Filter Function
open scoped Topology Manifold ContDiff Classical ENNReal 
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.ChapterIII.Plurisubharmonic LelongNumber
open MeasureTheory WeightedIntegral
open ComplexGeometry.Multiplier ComplexGeometry.HodgeVolume
open ComplexGeometry.AnalyticGeometry
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n k : ℕ}
    {D : Opens (H n)} {u : H n → WithBot ℝ} {φ : H n → EReal}
    {c : ℝ} {x : H n}

open ComplexGeometry.Slice

def tube (D : Opens (H n)) (k : ℕ) [NeZero k] : Opens (H (n+k)) :=
  ⟨domain k (D : Set (H n)),domain_open D.isOpen⟩

def zeroSlice (D : Opens (H n)) (k : ℕ) [NeZero k] (p : D) : tube D k :=
  ⟨incl n k p.val,incl_domain.mpr p.property⟩

theorem regular_slice (D : Opens (H n)) (k : ℕ) [NeZero k] :
    (Atlas.domain D).Regular (Atlas.domain (tube D k)) (zeroSlice D k) :=
  fun p => (Atlas.domain_map_iff (u := incl n k) p (fun _ => rfl)).mpr
    ((incl n k).analyticAt _)

theorem obstruction_analytic [NeZero k] (hu : Psh D u) (hc : 0 < c) :
    (Atlas.domain D).AnalyticSubset {p : D | p.val ∈ obstructed u c k} := by
  have hh : Psh (tube D k) (testWeight u c k) := test_psh D.isOpen hu hc
  have h := Atlas.analytic_preimage (nonintegrable_analytic hh) (regular_slice D k)
  exact h

/-- The neighborhoods supporting finite systems of equations can shrink
as k grows. Use arbitrary intersections of analytic sets on D itself. -/
theorem euclidean [NeZero n] (hu : Psh D u)
    (hf : ∀ x ∈ D, Valid u x) (hc : 0 < c) :
    (Atlas.domain D).AnalyticSubset {p : D | c ≤ number u p.val} := by
  let : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  let S := fun j : ℕ => {p : D | p.val ∈ obstructed u c (j+1)}
  have he : {p : D | c ≤ number u p.val} = ⋂ j : ℕ, S j := by
    ext p
    rw [mem_iInter]
    exact rate_iff D.isOpen hu p.property (hf _ p.property) hc
  rw [he]
  exact Oka.Grauert.AnalyticSets.arbitrary (Atlas.domain D).oka_atlas S
    (fun _ => obstruction_analytic hu hc)

theorem euclidean_dense [NeZero n] (hu : Psh D u)
    (hf : (D : Set (H n)) ⊆ closure {z | u z ≠ ⊥}) (hc : 0 < c) :
    (Atlas.domain D).AnalyticSubset {p : D | c ≤ number u p.val} :=
  euclidean hu (fun _ hx => ⟨D,D.isOpen,hx,hu,hf⟩) hc

end ANNS.ChapterIII.SiuLevels

