module

public import ANNS.ChapterIII.CountableSiuFamily

/-! # ANNS III.2.103. Transfer of Oka's arbitrary intersections and rational reduction of the analytic-locus input -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Branches Dimension AnalyticGeometry.Codimension
open Weil (Component)
open Atlas.Potential
open scoped ENat

variable {h : IsComplexManifold R} {a : h.chart.atlas.Pure n} {c b : ℝ}
    {P Q : Component R} {S T₀ : Global h.chart.atlas}

open Reduction

theorem analytic_iInter (h : IsComplexSpace R) {ι : Type} (E : ι → Set R.space)
    (ha : ∀ i,AnalyticSubset R (E i)) : AnalyticSubset R (⋂ i,E i) := by
  let _ := (complex h).hausdorff
  let _ := (complex h).countable
  let _ := remark_2_30 (complex h)
  apply (Reduction.analytic_iff h).mp
  rw [preimage_iInter]
  exact Oka.Grauert.AnalyticSets.arbitrary (Components.atlas h)
    (fun i ↦ topology R ⁻¹' E i) (fun i ↦ Components.analytic h (ha i))

def RationalLevels (R : LocRingSpC) (ν : R.space → ℝ) : Prop :=
  ∀ q : ℚ,0 < q → AnalyticSubset R {x | (q : ℝ) ≤ ν x}

def Cut (c : ℝ) := {q : ℚ // 0 < q ∧ (q:ℝ) < c}

theorem rational_eq (ν : R.space → ℝ) (hn : ∀ x,0 ≤ ν x) (c : ℝ) :
    {x | c ≤ ν x} = ⋂ q : Cut c, {x | (q.val : ℝ) ≤ ν x} := by
  ext x
  refine ⟨fun hx ↦ mem_iInter.mpr fun q ↦ q.property.2.le.trans hx,fun hx ↦ ?_⟩
  change c ≤ ν x
  by_contra! hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
  exact hq.not_ge (mem_iInter.mp hx (⟨q,Rat.cast_pos.mp ((hn x).trans_lt hq),hq'⟩ : Cut c))

theorem rational_iff (h : IsComplexSpace R) {ν : R.space → ℝ} (hn : ∀ x,0 ≤ ν x) :
    RationalLevels R ν ↔ AnalyticLevels R ν := by
  refine ⟨fun ha c _ ↦ ?_,fun ha q hq ↦ ha _ (Rat.cast_pos.mpr hq)⟩
  rw [rational_eq ν hn]
  exact analytic_iInter h _ fun q ↦ ha q.val q.property.1

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
