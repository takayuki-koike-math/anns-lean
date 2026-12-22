module

public import ANNS.ChapterIII.PshHessian
public import ANNS.ChapterIII.LeviComposition

/-! # ANNS III.2.83. The smooth case of holomorphic pullback with no rank assumption. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace ComplexTangent Levi Hypersurface Jet
open scoped Laplacian ComplexOrder ComplexConjugate

variable {n m : ℕ} {U : Set (H n)} {V : Set (H m)} {f : H n → ℝ} {a v x : H n} {z : ℂ}

variable {F : H m → H n}

theorem pull_levi {y : H m} (hf : ContDiffAt ℝ 2 f (F y)) (hF : AnalyticAt ℂ F y)
    (w : H m) :
    OneOne.h (hessian (lift (f ∘ F)) y) w w =
      OneOne.h (hessian (lift f) (F y)) (fderiv ℂ F y w) (fderiv ℂ F y w) := by
  have hc : ContDiffAt ℝ 2 (lift f ∘ F) y :=
    (smooth_lift hf).comp y (hF.contDiffAt.restrict_scalars ℝ)
  change OneOne.h (hessian (lift f ∘ F) y) w w = _
  rw [← levi_matrix hc,levi_comp (smooth_lift hf) hF,levi_matrix (smooth_lift hf)]

theorem smooth_pull (ho : IsOpen U) (hv : IsOpen V) (hf : ContDiffOn ℝ 2 f U)
    (hp : Psh U (Plane.ofReal f)) (hF : AnalyticOnNhd ℂ F V) (hm : MapsTo F V U) :
    Psh V (Plane.ofReal (f ∘ F)) := by
  have hc := hf.comp (show ContDiffOn ℝ 2 F V from fun y hy ↦
    ((hF y hy).contDiffAt.restrict_scalars ℝ).contDiffWithinAt) hm
  apply (psh_lines hv hc).mpr
  intro y hy w
  rw [pull_levi (hf.contDiffAt (ho.mem_nhds (hm hy))) (hF y hy)]
  exact (psh_lines ho hf).mp hp _ (hm hy) _

theorem decreasing_pull {G : ℕ → H n → ℝ} (ho : IsOpen U) (hv : IsOpen V)
    (hg : ∀ j, ContDiffOn ℝ 2 (G j) U) (hp : ∀ j, Psh U (Plane.ofReal (G j)))
    (hd : ∀ x ∈ U, Antitone (fun j ↦ G j x))
    (hF : AnalyticOnNhd ℂ F V) (hm : MapsTo F V U) :
    Psh V ((fun x ↦ ⨅ j, Plane.ofReal (G j) x) ∘ F) :=
  decreasing hv (fun j ↦ smooth_pull ho hv (hg j) (hp j) hF hm)
    (fun _ hy _ _ h ↦ WithBot.coe_le_coe.mpr (hd _ (hm hy) h))

end ANNS.ChapterIII.Plurisubharmonic
