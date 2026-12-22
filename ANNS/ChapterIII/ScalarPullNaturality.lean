module

public import ANNS.ChapterIII.FrameFormPull

/-! # ANNS III.2.100. Smooth weights and monotone regularizations commute with changes of coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

open Bidegree.WithFrame Bidegree.WithFrame.Connection Hypersurface

variable {x : H n}

open ANNS.ChapterIII.Jacobian

variable {F J : H n → H n} {G : ℕ → H n → ℝ}

theorem Descent.comp (d : Descent V u G) (h : Biholomorphic F J U V) :
    Descent U (u ∘ F) (fun j ↦ G j ∘ F) where
  differentiable j := (d.differentiable j).comp (Bidegree.from_chart h).smooth h.map
  psh j := proposition_2_83 (d.psh j) V.isOpen U.isOpen h.forward h.map
  anti _ hx := d.anti _ (h.map hx)
  inf _ hx := d.inf (h.map hx)

theorem multiply_pull (h : Biholomorphic F J Ω V) (hg : ContDiffOn ℝ ∞ g V)
    (hc : ContDiffOn ℝ ∞ (g ∘ F) Ω) (η : Field (Test V) n) :
    pullTest h (multiply (scalar V (smoothScalar hg)) η) =
      multiply (scalar Ω (smoothScalar hc)) (pullTest h η) := by
  apply includeForm_injective Ω
  apply evaluate_ext
  intro x hx
  rw [pullTest_apply h _ hx,include_ev,ev_multiply,scalar_eval,smul_mul_assoc,one_mul,
    map_smul,include_ev,ev_multiply,scalar_eval,smul_mul_assoc,one_mul,
    ← include_ev (pullTest h η),pullTest_apply h _ hx,(smoothScalar_eq hg (h.map hx)).eq_of_nhds,
    (smoothScalar_eq hc hx).eq_of_nhds,include_ev]
  rfl

theorem dd_pull (h : Biholomorphic F J Ω V) (T : Field (Current V) n) :
    pullCurrent h (Frame.dd T) = Frame.dd (pullCurrent h T) := by
  rw [Frame.dd,map_smul,formula_125_currents h,formula_125_currents h]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
