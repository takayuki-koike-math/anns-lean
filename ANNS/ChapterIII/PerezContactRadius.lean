module

public import ANNS.ChapterIII.PerezContactData
public import ANNS.ChapterIII.PerezContactAlgebra
public import ANNSUedaBridge.SiegelEnclosingRiemann

/-! # ANNS III.3.24. The finite maximal radius in an admissible domain. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

open SmallCycles SiegelDisc

theorem multiplier_norm (θ : ℝ) : ‖multiplier θ‖ = 1 := by
  rw [multiplier, ← rot_real, rot_norm]

theorem Admissible.ambient (a : Admissible f U) (hi : Irrational θ)
    (d : deriv f 0 = multiplier θ) : Ambient f (multiplier θ) U := by
  refine ⟨a.isOpen,a.zero,a.branches.regular.mono subset_closure,
    a.branches.fixed,d,multiplier_norm θ,?_⟩
  rw [multiplier, ← rot_real, irrational_iff]
  exact hi

/-- Schwarz's lemma bounds even the supremum of the radii by an ambient ball. -/
theorem chart_radius_le {S : ℝ≥0∞} {μ : ℂ} {g : ℂ → ℂ}
    (v : SiegelDisc.Chart g μ U φ S) (e : U ⊆ ball (0:ℂ) R) :
    S ≤ ENNReal.ofReal R := by
  by_contra! b
  obtain ⟨r,_,l,u⟩ := ENNReal.lt_iff_exists_real_btwn.mp b
  have hr := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le l)
  have j : ball (0:ℂ) r ⊆ eball 0 S := by
    rw [← eball_ofReal]
    exact eball_subset_eball u.le
  have t : MapsTo φ (ball 0 r) (closedBall (φ 0) R) := by
    rw [v.linear.zero]
    exact fun _ hz => ball_subset_closedBall (e (v.maps (j hz)))
  have k := Complex.norm_deriv_le_div_of_mapsTo_ball (v.hol.differentiableOn.mono j) t hr
  rw [v.linear.first,norm_one,le_div_iff₀ hr,one_mul] at k
  exact l.not_ge (ENNReal.ofReal_le_ofReal k)

/-- The extremal disc has positive finite radius and remembers its maximality. -/
theorem maximal_contact_disc (a : Admissible f U) (q : RealQuadratic θ)
    (d : deriv f 0 = multiplier θ) :
    ∃ φ R, ContactDisc f θ U φ R ∧ Largest f (multiplier θ) U φ (ENNReal.ofReal R) := by
  have u := a.ambient q.1 d
  obtain ⟨g,l,_⟩ := theorem_3_10_ii (u.hol 0 u.origin) u.zero d q.diophantine rfl
  obtain ⟨ψ,S,w⟩ := u.nonempty_iff.mpr ⟨g,l⟩
  obtain ⟨M,e⟩ := a.bounded.subset_ball 0
  have hn := (chart_radius_le w.toChart e).trans_lt ENNReal.ofReal_lt_top
  have hr := ENNReal.toReal_pos w.pos.ne' hn.ne
  have hs : eball (0:ℂ) S = ball 0 S.toReal := by
    rw [← eball_ofReal,ENNReal.ofReal_toReal hn.ne]
  refine ⟨ψ,S.toReal,⟨hr,w.linear.zero,w.linear.first,?_,?_,?_,?_⟩,?_⟩
  · rw [← hs]; exact w.hol
  · rw [← hs]; exact w.inj u
  · rw [← hs]; exact w.maps
  · rw [← hs]; exact fun _ hx => w.equation u hx
  · rwa [ENNReal.ofReal_toReal hn.ne]

end ANNS.ChapterIII.Dynamics.Perez
