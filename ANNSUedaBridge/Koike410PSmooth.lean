module

public import ANNSUedaBridge.Koike410PCompactified

/-! # ANNS V.4.10. Smooth factors of the radius in holomorphic coordinates -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 5900
set_option Elab.async false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}
    {L : HolBundle.Object A 1} {D : Presentation B J L}
    {x : X} {y : Y} {i j : J}

open LinearPart Plurisubharmonic AnalyticGeometry
namespace Projective

theorem smooth_comp {f : Y → ℝ} {g : X → Y} (hf : B.RealCAt ∞ f (g x))
    (hg : A.RegularAt B g x) : A.RealCAt ∞ (f ∘ g) x := by
  let a := A.chart x
  let b := B.chart (g x)
  have h : ContDiffAt ℝ ∞ (f ∘ b.e.symm) (Chart.coord a b g (a.e x)) := by
    rw [Chart.coord_at (A.mem x)]
    exact hf
  apply (h.comp (a.e x) (hg.2.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [a.e.tendsto_symm (A.mem x) |>.eventually
    (hg.1.eventually (b.e.eventually_left_inverse (B.mem _)))] with u hu
  exact congrArg f hu.symm

theorem smooth_congr {f g : X → ℝ} (hf : A.RealCAt ∞ f x) (h : g =ᶠ[𝓝 x] f) :
    A.RealCAt ∞ g x := by
  unfold RealCAt RealCIn at *
  exact hf.congr_of_eventuallyEq (h.comp_tendsto ((A.chart x).e.tendsto_symm (A.mem x)))

theorem smooth_inverse {f : X → ℝ} (hf : A.RealCAt ∞ f x) (hp : 0 < f x) :
    A.RealCAt ∞ (fun u => (f u)⁻¹) x := by
  unfold RealCAt RealCIn at *
  exact hf.inv (by rw [comp_apply,(A.chart x).e.left_inv (A.mem x)];exact hp.ne')

theorem smooth_good {f : X → ℂ} (h : A.Good f x) :
    ContDiffAt ℝ ∞ (f ∘ (A.chart x).e.symm) ((A.chart x).e x) := by
  unfold Good InChart at h
  exact h.contDiffAt.restrict_scalars ℝ

variable {t : D.Reduction} (P : Gauge t.unit) {a : X} {z : X × ℂ}

theorem smooth_affine (y : Y) : B.RealCAt ∞ (radius P ∘ embed D) y :=
  smooth_inverse (f := P.Φ) (P.mild y).1 (by unfold Gauge.Φ; positivity)

theorem smooth_weight (h : z.1 ∈ t.unit.U (i,a)) :
    (A.prod line).RealCAt ∞ (weight P i a) z := by
  let R := A.prod line
  let e := (R.chart z).e
  have c := smooth_good ((scale_good h).comp (F := Prod.fst) (Atlas.fst A line z))
  have d := smooth_good (line_iff.mp (Atlas.snd A line z))
  have ph : R.PluriharmonicOn (P.h (i,a) ∘ Prod.fst) (Prod.fst ⁻¹' (t.unit.U (i,a) : Set X)) :=
    fun u hu => (P.prim.1 _ _ hu).comp (Atlas.fst A line u)
  have f : ContDiffAt ℝ ∞ ((P.h (i,a) ∘ Prod.fst) ∘ e.symm) (e z) :=
    ph.smooth ((t.unit.U (i,a)).isOpen.preimage continuous_fst)
      (R.admits_chart z) (R.mem z) h
  exact (d.norm_sq ℂ).add ((c.add (d.mul f)).norm_sq ℂ)

theorem smooth_frame (h : z.1 ∈ t.unit.U (i,a)) :
    (A.prod line).RealCAt ∞ (frameNorm P i a) z := by
  have hx := weight_pos P h
  apply smooth_inverse (f := fun p => Real.sqrt (weight P i a p)) _ (Real.sqrt_pos.mpr hx)
  have g := smooth_weight P h
  unfold RealCAt RealCIn at g
  exact g.sqrt (by rw [comp_apply,((A.prod line).chart z).e.left_inv ((A.prod line).mem z)]
                   exact hx.ne')

end Projective

end
end ANNS.ChapterV.Affine
