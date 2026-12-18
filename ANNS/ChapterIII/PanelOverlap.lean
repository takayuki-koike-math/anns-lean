module

public import ANNS.ChapterIII.PanelBlowdown
public import ANNS.ChapterIII.ProjectiveInfinity

/-! # ANNS III.2.73. The overlap of the two charts and the three distinct points 0, 1 and infinity. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Panel

open ANNS.Projective ProjectiveAtlas Tautological

variable (a : Panel M) [T1Space X]

theorem first_dir (z : H 2) :
    line (basis 1) (a.center.inner (a.first.loc z)) =
      ProjectiveMetric.affinePoint 0 (z 1) := by
  change line (basis 1) (a.center.inner (a.center.inner.symm
    (writeChart (basis 1) (frame (basis 1) 0) (flip.symm z)))) = _
  rw [a.center.inner.right_inv (a.inner_target _)]
  apply congrArg (ProjectiveAtlas.point (ProjectiveAtlas.pivot (0 : Fin 2)))
  funext j
  rw [Subsingleton.elim j 0]
  rfl

theorem second_dir (z : H 2) :
    line (basis 1) (a.center.inner (a.second.loc z)) =
      ProjectiveMetric.affinePoint 1 (z 0) := by
  change line (basis 1) (a.center.inner (a.center.inner.symm
    (writeChart (basis 1) (frame (basis 1) 1) z))) = _
  rw [a.center.inner.right_inv (a.inner_target _)]
  apply congrArg (ProjectiveAtlas.point (ProjectiveAtlas.pivot (1 : Fin 2)))
  funext j
  rw [Subsingleton.elim j 0]
  rfl

theorem overlap (r t : ℂ) (ht : t ≠ 0) :
    a.first.loc ![r,t] = a.second.loc ![t⁻¹,r*t] := by
  have h : fstMap ![r,t] = sndMap ![t⁻¹,r*t] := by
    apply pair_ext
    · change r = t⁻¹ * (r*t)
      rw [mul_comm r,inv_mul_cancel_left₀ ht]
    rfl
  apply a.center.inner.injOn (x₁ := a.first.loc ![r,t]) (x₂ := a.second.loc ![t⁻¹,r*t])
  · exact (a.first.mem _).1.1
  · exact (a.second.mem _).1
  apply Tautological.ext (basis 1)
  · rw [a.first_dir,a.second_dir]
    exact ProjectiveMetric.other_point 1 0 (by decide) ht
  rw [a.center.chart_proj,a.center.chart_proj,a.first_map,a.second_map,h]

theorem infinity (z : H 2) :
    a.first.loc z ≠ a.second.origin := by
  intro he
  have h := a.second_dir 0
  rw [← show a.first.loc z = a.second.loc 0 from he,a.first_dir] at h
  have hm : ProjectiveMetric.axis (1 : Fin 2) ∈
      (ProjectiveAtlas.localMap (ProjectiveAtlas.pivot (0 : Fin 2))).source := by
    rw [show ProjectiveMetric.axis (1 : Fin 2) = ProjectiveMetric.affinePoint 0 (z 1) from h.symm]
    exact point_mem _ _
  exact (by decide : (0 : Fin 2) ≠ 1) (ProjectiveMetric.axis_window 1 0 hm)

theorem three :
    a.first.origin ≠ a.first.loc ![0,1] ∧ a.first.loc ![0,1] ≠ a.second.origin ∧
      a.first.origin ≠ a.second.origin :=
  ⟨fun he ↦ zero_ne_one (α := ℂ) (congrFun (a.first.inj he) 1),a.infinity _,a.infinity _⟩

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
