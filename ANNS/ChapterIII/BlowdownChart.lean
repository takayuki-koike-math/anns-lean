module

public import ANNS.ChapterIII.BlowdownParameters
public import ANNS.ChapterIII.ChartFromInverse

/-! # ANNS III.2.15 (144). Explicit charts for the total space of the blow-up. -/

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

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

variable (e : Frame E n)

def readChart (z : Total b) : H (n+1) :=
  (Slice.blocks n 1).symm (ratios e (line b z),fun _ ↦ lead e (beta b z))

def writeChart (w : H (n+1)) : Total b :=
  param b e (Slice.first n 1 w) (Slice.last n 1 w 0)

theorem blocks_read (z : Total b) :
    Slice.blocks n 1 (readChart b e z) =
      (ratios e (line b z),fun _ ↦ lead e (beta b z)) :=
  (Slice.blocks n 1).apply_symm_apply _

theorem good_read {z : Total b} (hz : line b z ∈ window e) :
    (structureAtlas b).Good (readChart b e) z := by
  have hu := (good_chart (admissible b e) hz).comp (projection b z)
  have ht : (structureAtlas b).Good (fun y ↦ fun _ : Fin 1 ↦ lead e (beta b y)) z :=
    good_pi.mpr fun _ ↦ (good_beta b z).postcomp ((lead e).analyticAt _)
  have hg : (structureAtlas b).Good
      (fun y ↦ (ratios e (line b y),fun _ : Fin 1 ↦ lead e (beta b y))) z :=
    AnalyticAt.prod hu ht
  exact hg.postcomp ((Slice.blocks n 1).symm.analyticAt _)

theorem regular_write : (plain (n+1)).Regular (structureAtlas b) (writeChart b e) :=
  fun w ↦ param_regular b e (plain_iff.mpr ((Slice.first n 1).analyticAt _))
    (good_pi.mp (plain_iff.mpr ((Slice.last n 1).analyticAt w)) 0)

def coord : OpenPartialHomeomorph (Total b) (H (n+1)) where
  toFun := readChart b e
  invFun := writeChart b e
  source := line b ⁻¹' (window e : Set (ℙ ℂ E))
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := point_mem _ _
  left_inv' z h := by
    change param b e (Slice.blocks n 1 (readChart b e z)).1
      ((Slice.blocks n 1 (readChart b e z)).2 0) = _
    rw [blocks_read]
    exact recover b e h
  right_inv' w _ := by
    apply (Slice.blocks n 1).injective
    rw [blocks_read,writeChart,param_line,ratios_point,param_lead]
    exact Prod.ext rfl (funext fun i ↦ congrArg (Slice.last n 1 w) (Subsingleton.elim 0 i))
  open_source := (window e).isOpen.preimage (projection b).continuous
  open_target := isOpen_univ
  continuousOn_toFun _ h := (good_read b e h).continuousAt.continuousWithinAt
  continuousOn_invFun := (regular_write b e).continuous.continuousOn

theorem admitted : (structureAtlas b).Admits ⟨n+1,coord b e⟩ :=
  admits_of_inverse _ (fun _ h ↦ good_read b e h) (fun w _ ↦ regular_write b e w)

theorem pure : (structureAtlas b).Pure (n+1) := by
  intro z
  obtain ⟨i,hi⟩ := (coordinates b).cover z.proj
  exact dim_eq (admitted b i) hi

end Tautological

end ANNS.ChapterIII.ComplexGeometry
