module

public import ANNS.ChapterIII.CurveNormEvaluation
public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS III.2.23. The complex plane and the open unit disk with their global coordinates -/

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

namespace Tangent

open HolBundle.Presentation Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open FubiniStudy
open scoped TensorProduct ComplexConjugate ComplexOrder

variable {A : Atlas X} (h : A.Pure 1)

def singleCover (p : X) {c t : ℝ} (ht : 0 < t)
    (hs : ∀ x, x ∈ (h.coord p).source)
    (hr : ∀ z ∈ (h.coord p).target, 0 < radial c z) : RadialCover h Unit c t where
  center _ := p
  cover _ := ⟨(),hs _⟩
  positive := ht
  target _ := hr
  change _ _ x hi _ := by
    rw [← curve_coeff _ hi hi,
      Metric.self_coeff _ ((curve_base _ _ _).mpr (hs x)),norm_one,one_pow,one_mul]

def euclideanCover : RadialCover line_pure Unit 0 (1/2) :=
  singleCover line_pure 0 (by norm_num) (fun _ ↦ mem_univ _) (fun _ _ ↦ by
    rw [radial_zero]; norm_num)

def euclidean : (bundle line_pure).data.Metric := euclideanCover.metric

def disk : Opens ℂ := ⟨{z | ‖z‖ < 1},isOpen_lt continuous_norm continuous_const⟩

def origin : disk := ⟨0,by show ‖(0:ℂ)‖ < 1; simp⟩

def diskChart : OpenPartialHomeomorph disk (H 1) :=
  (disk.openPartialHomeomorphSubtypeCoe ⟨origin⟩).trans lineHomeo.toOpenPartialHomeomorph

theorem disk_source (z : disk) : z ∈ diskChart.source :=
  ⟨mem_univ _,mem_univ _⟩

theorem disk_target (w : H 1) : w ∈ diskChart.target ↔ ‖w 0‖ < 1 :=
by
  constructor
  · intro h
    rw [← diskChart.right_inv h]
    exact (diskChart.symm w).property
  · intro h
    have ht := diskChart.map_source (disk_source ⟨w 0,h⟩)
    have he : diskChart ⟨w 0,h⟩ = w := lineHomeo.apply_symm_apply w
    exact he ▸ ht

def diskAtlas : Atlas disk where
  chart _ := ⟨1,diskChart⟩
  mem := disk_source
  transition _ _ _ hx _ := Chart.identity (a := ⟨1,diskChart⟩) hx

theorem disk_pure : diskAtlas.Pure 1 := fun _ ↦ rfl

def poincareCover : RadialCover disk_pure Unit (-1) 2 :=
  singleCover disk_pure origin (by norm_num) disk_source
    (fun z hz ↦ (disk_iff _).mpr ((disk_target z).mp hz))

def poincare : (bundle disk_pure).data.Metric := poincareCover.metric

end Tangent

end ANNS.ChapterIII.ComplexGeometry
