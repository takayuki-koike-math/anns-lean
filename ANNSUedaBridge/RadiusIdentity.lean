module

public import ANNSUedaBridge.RadiusCoefficients

/-! # ANNS III.3.11. Exact radii of the formal series and uniqueness on open disks. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

variable {p : Series} {u : ℂ}

variable {g : ℂ → ℂ} {t : ℝ}

open SiegelMajorant
variable {b a : ℕ → ℂ}


theorem normal_coeff (α : ℝ) : (normal α).coeff = factors α := expansion_coeff _

theorem Exact.radius (a : Exact α r) : (normal α).radius = ENNReal.ofReal r := by
  refine le_antisymm (le_of_not_gt ?_) a.1.radius
  intro t
  obtain ⟨s,_,u,v⟩ := ENNReal.lt_iff_exists_real_btwn.mp t
  have l := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg a.1.pos.le).mp u
  exact a.2 _ l ⟨_,disc_of_radius (factors_graph a.1.irrational) (a.1.pos.trans l) v.le⟩

theorem Disc.powers (a : Disc α r h) :
    HasFPowerSeriesOnBall h (normal α) 0 (ENNReal.ofReal r) := by
  have u : Available α r := ⟨_,a⟩
  have d := ENNReal.ofReal_pos.mpr a.pos
  have w := ((normal α).hasFPowerSeriesOnBall (d.trans_le u.radius)).mono d u.radius
  obtain ⟨p,v⟩ := a.lin.analytic
  have t : p = normal α :=
    coefficient_ext (fun j => congrFun ((a.factors_eq v).trans (normal_coeff α).symm) j)
  have b := (same_germ w.hasFPowerSeriesAt v).mpr t.symm
  apply w.congr
  rw [eball_ofReal]
  exact u.canonical.hol.eqOn_of_preconnected_of_eventuallyEq a.hol
    (convex_ball _ _).isPreconnected (mem_ball_self a.pos) b

theorem Disc.sum (a : Disc α r h) (hz : z ∈ ball (0:ℂ) r) :
    HasSum (fun j => z^j * factors α j) (h z) := by
  have u := series_sum a.powers (by rwa [eball_ofReal] :
    z ∈ eball (0:ℂ) (ENNReal.ofReal r))
  rwa [normal_coeff] at u

theorem Disc.unique (a : Disc α r h) (w : Disc α r g) : EqOn h g (ball 0 r) :=
  fun _ hz => (a.sum hz).unique (w.sum hz)

end Stability
end
end ANNS.ChapterIII.Dynamics
