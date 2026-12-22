module

public import ANNS.ChapterIII.ToroidalQuadratic
public import ANNS.ChapterIII.KazamaResidual

/-! # ANNS III.2.202. An obstruction carried by factors which are exponentials of summands -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

/-- A theta representation of an exponential factor forces the
underlying additive summand to be cobordant to constants. -/
theorem Summand.factor_iff (s : Summand (periods a θ)) :
    s.factor.Linearizable ↔ s.ConstantGauge := by
  rw [Factor.linearizable_iff]
  constructor
  · rintro ⟨H,hH,i⟩
    apply s.adjust_gauge (h:=hH)
    let w := s.adjust H hH
    have e (k : Lattice) : ∃ (L : Lin), ∀ x,w.value k x = L x + w.value k 0 := by
      obtain ⟨L,c,h⟩ := i k
      have hk (x : E) : Complex.exp (w.value k x) = Complex.exp (L x + c) :=
        (Factor.summand_adjust s hH k x).symm.trans (h x)
      refine ⟨L,fun x => ?_⟩
      have ht := log_diff (w.hol k) (g:=fun z => L z + c)
        (fun z => (L.analyticAt z).add analyticAt_const) hk x
      rw [map_zero] at ht
      linear_combination ht
    choose L hL using e
    exact w.gauge_of_linear L hL
  rintro ⟨H,c,hH,h⟩
  refine ⟨H,hH,fun k => ⟨0,c k,fun x => ?_⟩⟩
  rw [Factor.summand_adjust]
  change Complex.exp (s.value k x - _) = Complex.exp (0 + _)
  rw [h,add_sub_cancel_left,zero_add]

def AllTheta (a : ℂ) (θ : ℝ) : Prop :=
  ∀ F : Factor (periods a θ), F.Linearizable

theorem AllTheta.constant (h : AllTheta a θ) : AllConstant a θ :=
  fun s => s.factor_iff.mp (h _)

theorem wild_factor (A : Windows a) (h : AsymptoticallyZero θ) :
    ∃ s : Summand (periods a θ),¬s.factor.Linearizable := by
  have e : ¬ AllConstant a θ := fun g => h.2 ((summand_criterion A h.1).mp g)
  obtain ⟨s,hs⟩ := not_forall.mp e
  exact ⟨s,fun i => hs (s.factor_iff.mp i)⟩

end ANNS.ChapterIII.Kazama.Toroidal
