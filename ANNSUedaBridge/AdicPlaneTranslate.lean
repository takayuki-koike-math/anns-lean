module

public import ANNSUedaBridge.AdicPlaneCoefficients

/-! # ANNS IV.2.20. Translation along the base commutes with divided differences of every order -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

def shifted (z : ℂ) (f : E → ℂ) (q : E) : ℂ := f (q + point z)

theorem shifted_at (h : AnalyticAt ℂ f (point z)) : AnalyticAt ℂ (shifted z f) 0 :=
  h.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add _)

theorem shift_slope (f : E → ℂ) (z : ℂ) :
    ySlope (shifted z f) = shifted z (ySlope f) := by
  funext q
  simp only [shifted,point,ySlope,Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,add_zero]

theorem shift_iterate (f : E → ℂ) (z : ℂ) (n : ℕ) :
    ySlope^[n] (shifted z f) = shifted z (ySlope^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,shift_slope,iterate_succ_apply']

theorem shift_coeff (f : E → ℂ) (z : ℂ) (n : ℕ) (t : ℂ) :
    coefficient (shifted z f) n t = coefficient f n (t+z) := by
  unfold coefficient
  rw [shift_iterate]
  simp only [shifted,point,Prod.mk_add_mk,add_zero]

theorem coeff_regular (h : AnalyticAt ℂ f (point z)) (n : ℕ) :
    AnalyticAt ℂ (coefficient f n) z := by
  have t := (Cylinder.regular n (shifted_at h)).comp_of_eq
    (analyticAt_id.sub analyticAt_const) (sub_self z)
  apply t.congr
  exact Eventually.of_forall fun y => (shift_coeff f z n (y-z)).trans
    (congrArg (coefficient f n) (sub_add_cancel y z))

theorem coeff_at (h : AnalyticAt ℂ f (point z)) (n : ℕ) :
    PowerSeries.coeff n (expansion (Oka.germAt f (point z) h)) =
      Oka.germAt (coefficient f n) z (coeff_regular h n) :=
  (Cylinder.formula n (shifted_at h)).trans
    (Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall (shift_coeff f z n))))

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
