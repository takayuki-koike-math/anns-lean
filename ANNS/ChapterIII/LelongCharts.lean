module

public import ANNS.ChapterIII.CurrentLelongNumber
public import ANNS.ChapterIII.AtlasCurrentData

/-! # ANNS III.2.102. Chart invariance in (174) on the whole atlas of a complex manifold -/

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
namespace Atlas

open Plurisubharmonic Plurisubharmonic.LelongNumber
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

def lelongIn (a : Chart X) (u : X → WithBot ℝ) (x : X) :=
  number (u ∘ a.e.symm) (a.e x)

def lelong (A : Atlas X) (u : X → WithBot ℝ) (x : X) :=
  lelongIn (A.chart x) u x

theorem lelong_change (ha : A.Admits a) (hb : A.Admits b) (hx : x ∈ a.e.source)
    (hy : x ∈ b.e.source) (u : X → WithBot ℝ) : lelongIn a u x = lelongIn b u x := by
  have ht : Chart.coord a b id (a.e x) = b.e x := Chart.coord_at hx
  have hf := (ha.transition hb hx hy).2.differentiableAt
  have hg : DifferentiableAt ℂ (Chart.coord b a id) (Chart.coord a b id (a.e x)) := by
    rw [ht]
    exact (hb.transition ha hy hx).2.differentiableAt
  unfold lelongIn
  rw [← ht]
  apply LelongNumber.invariant hf hg
  · filter_upwards [a.e.open_target.mem_nhds (a.e.map_source hx),
      (a.e.tendsto_symm hx).eventually (b.e.eventually_left_inverse hy)] with z hz he
    change a.e (b.e.symm (b.e (a.e.symm z))) = z
    rw [he,a.e.right_inv hz]
  · rw [ht]
    filter_upwards [b.e.open_target.mem_nhds (b.e.map_source hy),
      (b.e.tendsto_symm hy).eventually (a.e.eventually_left_inverse hx)] with z hz he
    change b.e (a.e.symm (a.e (b.e.symm z))) = z
    rw [he,b.e.right_inv hz]
  filter_upwards [(a.e.tendsto_symm hx).eventually (b.e.eventually_left_inverse hy)] with z he
  exact congrArg u he.symm

theorem lelong_chart (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.lelong u x = number (u ∘ a.e.symm) (a.e x) :=
  lelong_change (A.admits_chart x) ha (A.mem x) hx u

theorem lelong_shift (h : Potential.SameAt A x u v) : A.lelong u x = A.lelong v x := by
  obtain ⟨r,hr⟩ := h
  have hc : ContinuousAt r x :=
    Complex.continuous_re.continuousAt.comp hr.self_of_nhds.1.continuousAt
  have ht := (A.chart x).e.tendsto_symm (A.mem x)
  exact continuous_shift (w := r ∘ (A.chart x).e.symm) (by
    rw [ContinuousAt,Function.comp_apply,(A.chart x).e.left_inv (A.mem x)]
    exact hc.tendsto.comp ht)
    ((ht.eventually hr).mono fun _ hy ↦ hy.2)

end Atlas
end ANNS.ChapterIII.ComplexGeometry
