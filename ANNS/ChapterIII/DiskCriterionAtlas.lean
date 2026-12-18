module

public import ANNS.ChapterIII.DiskFromChart
public import ANNS.ChapterIII.DiskTestAffine

/-! # ANNS III.2.88. Both directions of the disk criterion on a manifold without the external singular case. -/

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

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

open Tangent

theorem psh_of_disks (hu : UpperSemicontinuous u) (hd : DiskTest A.object u) :
    A.PshOn u univ := by
  intro x _
  let a := A.chart x
  have ha := A.admits_chart x
  have hu' := (hu.upperSemicontinuousOn univ).comp a.e.continuousOn_symm
    (mapsTo_univ _ _)
  refine ⟨a.e.target,a.e.open_target,a.e.map_source (A.mem x),
    psh_of_disk_tests a.e.open_target hu' ?_⟩
  intro γ hγ hi
  let φ := disk_morphism ha hγ hi
  refine ⟨_,hd φ,?_⟩
  intro z hz
  exact readOpen_val (u ∘ φ.val.base) (⟨z,show z ∈ disk by rw [← SetLike.mem_coe,disk_ball]; exact hz⟩ : disk)

theorem theorem_2_88 [T2Space X] [SecondCountableTopology X] (hu : UpperSemicontinuous u) :
    A.PshOn u univ ↔ DiskTest A.object u :=
  ⟨fun h ↦ disk_necessary (space_psh.mpr h),psh_of_disks hu⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
