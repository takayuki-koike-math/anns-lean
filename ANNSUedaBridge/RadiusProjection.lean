module

public import ANNSUedaBridge.RadiusBox

/-! # ANNS III.3.11. The set of angles with a prescribed lower bound on the radius is closed. -/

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


theorem disc_of_radius (q : (α,b) ∈ graph) (hr : 0 < r)
    (w : ENNReal.ofReal r ≤ (expansion b).radius) :
    Disc α r (expansion b).sum := by
  have d := ENNReal.ofReal_pos.mpr hr
  have p := ((expansion b).hasFPowerSeriesOnBall (d.trans_le w)).mono d w
  refine ⟨hr,?_,by simpa only [eball_ofReal] using p.analyticOnNhd⟩
  apply (analytic_iff (polynomial α) (Quadratic.zero α) (Quadratic.first α)
    p.hasFPowerSeriesAt).mpr
  rw [expansion_coeff]
  exact q

theorem available_iff (hr : 0 < r) :
    Available α r ↔ ∃ b ∈ box r, (α,b) ∈ graph := by
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨p,v⟩ := a.lin.analytic
    exact ⟨p.coeff,(mem_box hr).mpr (a.coeff v),
      (analytic_iff (polynomial α) (Quadratic.zero α) (Quadratic.first α) v).mp a.lin⟩
  rintro ⟨b,w,t⟩
  exact ⟨_,disc_of_radius t hr (box_radius hr w)⟩

theorem available_closed (hr : 0 < r) : IsClosed {α | Available α r} := by
  let _ : CompactSpace (box r) := isCompact_iff_compactSpace.mp (box_compact r)
  let F : ℝ × (box r) → Pair := fun x => (x.1,x.2.val)
  have c : Continuous F := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have t : {α | Available α r} = Prod.fst '' (F ⁻¹' graph) := by
    ext α
    rw [mem_ofPred_eq,available_iff hr]
    constructor
    · rintro ⟨b,w,u⟩
      exact ⟨(α,⟨b,w⟩),u,rfl⟩
    rintro ⟨⟨γ,⟨b,w⟩⟩,u,rfl⟩
    exact ⟨b,w,u⟩
  rw [t]
  exact isClosedMap_fst_of_compactSpace _ (graph_closed.preimage c)

end Stability
end
end ANNS.ChapterIII.Dynamics
