module

public import ANNS.ChapterIII.PanelSections

/-! # ANNS III.2.73. Straightening a graph x = y^k and reading its multiplicity. -/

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

open ANNS.ChapterIII.VanishingOrder PlaneCusp Oka.Grauert.Coordinate

def reflect (k : ℕ) (z : H 2) : H 2 := ![z 1 ^ k - z 0,z 1]

theorem reflect_analytic (k : ℕ) (z : H 2) : AnalyticAt ℂ (reflect k) z := by
  apply plain_iff.mp
  apply good_pi.mpr
  intro j
  apply plain_iff.mpr
  fin_cases j
  · exact ((analytic_coord 1 z).pow k).sub (analytic_coord 0 z)
  exact analytic_coord 1 z

theorem involutive (k : ℕ) (z : H 2) : reflect k (reflect k z) = z :=
  pair_ext (sub_sub_cancel (z 1 ^ k) (z 0)) rfl

def reflection (k : ℕ) : H 2 ≃ₜ H 2 where
  toFun := reflect k
  invFun := reflect k
  left_inv := involutive k
  right_inv := involutive k
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦ (reflect_analytic k z).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun z ↦ (reflect_analytic k z).continuousAt

def shear (a : Panel M) (k : ℕ) : Panel M where
  e := a.e.trans (reflection k).toOpenPartialHomeomorph
  admitted := a.admitted.post (fun _ _ ↦ reflect_analytic k _) (fun _ _ ↦ reflect_analytic k _)
  full := by
    rw [OpenPartialHomeomorph.trans_target,a.full,preimage_univ,inter_univ]
    rfl

theorem shear_origin (a : Panel M) {k : ℕ} (hk : 0 < k) : (a.shear k).origin = a.origin := by
  apply congrArg a.loc
  exact pair_ext (by change 0 ^ k - 0 = (0 : ℂ); rw [zero_pow hk.ne',sub_zero]) rfl

abbrev ord (s : Sec Node.A) := pointOrder (globalGerm Node.A.object (0 : H 2) s)
abbrev x₀ := axisFunction 0
abbrev y₀ := axisFunction 1

theorem axis_value (i : Fin 2) (z : H 2) : value Node.A z (axisFunction i) = z i :=
  Atlas.value (Node.coord i) ⟨z,trivial⟩

theorem first_order : ord x₀ = 1 := by
  have e := standard.swap.order_in_chart x₀ (s := y₀) (fun z ↦
    (axis_value _ _).trans (axis_value _ z).symm)
  exact e.trans Plane.line_order

theorem graph_order {k : ℕ} (hk : 0 < k) : ord (y₀ ^ k - x₀) = 1 := by
  have e := (standard.shear k).order_in_chart (y₀ ^ k - x₀) (s := x₀) (by
    intro z
    rw [map_sub,map_pow,axis_value,axis_value,axis_value]
    exact sub_sub_cancel (z 1 ^ k) (z 0))
  rw [shear_origin standard hk] at e
  exact e.trans first_order

end Panel

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
