module

public import ANNS.ChapterIII.CurveEllipticCover
public import ANNS.ChapterIII.PlaneAndDisk

/-! # ANNS III.2.178. Liouville excludes an entire parametrization of the unit disk -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open Tangent ANNS.ChapterIII.FiberExpansion.Elliptic

theorem disk_regular : diskAtlas.Regular line (Subtype.val : disk → ℂ) := by
  intro z
  apply line_iff.mpr
  change AnalyticAt ℂ ((Subtype.val : disk → ℂ) ∘ diskChart.symm) (diskChart z)
  apply (toPlane.analyticAt (diskChart z)).congr
  filter_upwards [diskChart.open_target.mem_nhds (diskChart.map_source (disk_source z))] with w hw
  exact congrArg toPlane (diskChart.right_inv hw).symm

theorem disk_noncompact : ¬CompactSpace disk := by
  intro h
  have hc := isCompact_range (continuous_subtypeVal (p:=fun x : ℂ => x ∈ disk))
  rw [Subtype.range_coe] at hc
  have hd : IsClopen (disk : Set ℂ) := ⟨hc.isClosed,disk.isOpen⟩
  have he := hd.eq_univ ⟨0,origin.property⟩
  have hi : (1 : ℂ) ∈ (disk : Set ℂ) := he.symm ▸ mem_univ _
  exact (lt_irrefl (1:ℝ)) (by simpa using (show ‖(1:ℂ)‖ < 1 from hi))

theorem disk_liouville {f : ℂ → disk} (hf : line.Regular diskAtlas f) (z w : ℂ) :
    f z = f w := by
  let g := (Subtype.val : disk → ℂ) ∘ f
  have hd : Differentiable ℂ g := fun a =>
    (line_good.mp (line_iff.mp ((disk_regular.comp hf) a))).differentiableAt
  have hb : Bornology.IsBounded (range g) := by
    apply (isBounded_ball (x:=(0:ℂ)) (r:=1)).subset
    rintro _ ⟨a,rfl⟩
    rw [mem_ball,dist_zero_right]
    exact (f a).property
  exact Subtype.ext (hd.apply_eq_apply_of_bounded hb z w)

theorem disk_not_plane : ¬Nonempty (line.Biholo diskAtlas) := by
  rintro ⟨e⟩
  exact zero_ne_one (e.e.injective (disk_liouville e.hol 0 1))

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
