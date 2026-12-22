module

public import ANNS.ChapterIII.HopfQuotient
public import ANNS.ChapterIII.HopfProductLoops
public import ANNS.ChapterI.MonoDegreeOne

/-! # ANNS III.2.129. The real three-sphere contributes no additive periods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

def round : S ≃ₕ ANNS.Spheres.Round 3 := by
  let F := ANNS.Spheres.Eucl 4
  have e : Module.finrank ℝ E = Module.finrank ℝ F := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex]
    simp [E,F,ANNS.Spheres.Eucl]
  let a : E ≃ₜ F := (ContinuousLinearEquiv.ofFinrankEq e).toHomeomorph
  exact ((ANNS.Spheres.puncturedHomotopyEquiv E).symm.trans
    (ANNS.Spheres.puncturedHomeomorph a).toHomotopyEquiv).trans
    (ANNS.Spheres.puncturedHomotopyEquiv F)

theorem sphere_path : PathConnectedSpace S := by
  let := ANNS.Spheres.unit_path 3 (by decide)
  exact ANNS.Spheres.path_of_homotopy round

theorem sphere_one_zero : Subsingleton (IntegralSingularHomology S 1) :=
  ModuleCat.isZero_iff_subsingleton.mp ((ANNS.Spheres.off_degree 3 1 (by decide) (by decide)).of_iso
    (homologyIso round 1))

theorem sphere_character (v : S) (G : Type) [CommGroup G] : Subsingleton (Pi1 S v →* G) := by
  let := sphere_path
  let := sphere_one_zero
  let e := ANNS.CousinData.Flat.characterEquiv v G
  exact ⟨fun f g ↦ e.injective (by
    apply LinearMap.ext
    intro x
    rw [Subsingleton.elim x 0,map_zero,map_zero])⟩

theorem compact : CompactSpace (Space ha hb) := (homeo ha hb).symm.compactSpace
theorem hausdorff : T2Space (Space ha hb) := (homeo ha hb).symm.t2Space
theorem path : PathConnectedSpace (Space ha hb) := by
  let := sphere_path
  exact (homeo ha hb).symm.pathConnectedSpace

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
