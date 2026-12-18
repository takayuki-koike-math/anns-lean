module

public import ANNS.ChapterIII.PshOpenAtlas
public import ANNS.ChapterIII.PlaneAndDisk

/-! # ANNS III.2.88. The complex line and the ordinary unit disk with their actual atlases. -/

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

open ANNS.OneVariable

theorem line_subharmonic {W : Set ℂ} {v : ℂ → WithBot ℝ} (hv : line.PshOn v W) :
    SubharmonicOn v W := by
  have hp : Psh (lineHomeo.symm ⁻¹' W) (v ∘ lineHomeo.symm) :=
    (psh_coords (line.admits_chart 0) hv).mono (fun _ hy ↦ ⟨trivial,hy⟩)
  let e : H 1 := fun _ ↦ 1
  have he : e ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hh : lineHomeo.symm ∘ Plurisubharmonic.line 0 e = id := by
    ext z
    change ((0 : ℂ) + z • (1 : ℂ)) = z
    simp
  have h := hp.slice 0 e he
  rw [Function.comp_assoc,hh,Function.comp_id,← preimage_comp,hh,preimage_id] at h
  exact h

open Tangent

theorem disk_ball : (disk : Set ℂ) = ball 0 1 := by
  ext z
  change ‖z‖ < 1 ↔ _
  rw [mem_ball,dist_zero_right]

theorem disk_val : diskAtlas.Regular line Subtype.val := by
  intro z
  exact line_iff.mpr ((good_pi.mp (good_chart (diskAtlas.admits_chart z)
    (diskAtlas.mem z))) (0 : Fin 1))

theorem disk_from_open : (line.openAtlas disk).Regular diskAtlas id := by
  intro z
  apply (regularAt_iff (diskAtlas.admits_chart z) (diskAtlas.mem z)).mpr
  exact ⟨continuousAt_id,fun _ ↦ line_iff.mp ((line.open_embedding disk).immersion.regular z)⟩

theorem disk_subharmonic {v : disk → WithBot ℝ} (hv : diskAtlas.PshOn v univ) :
    SubharmonicOn (readOpen disk v) (ball 0 1) := by
  rw [← disk_ball]
  exact line_subharmonic ((read_psh line disk v).mp fun z _ ↦
    PshAt.comp (F := id) (hv z trivial) (disk_from_open z))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
