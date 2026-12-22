module

public import ANNS.ChapterIII.KodairaEigen
public import ANNS.ChapterIII.LeviComposition

/-! # ANNS III.2.136. Continuity of the complex Hessian with parameters -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {z : H n} {p : E}

theorem levi_slice {F : H n × E → ℂ} (h : ContDiffAt ℝ 2 F (z,p)) (u v : H n) :
    levi (fun w => F (w,p)) z u v = levi F (z,p) (u,0) (v,0) := by
  let i : H n → H n × E := fun w => (w,p)
  have hi (w : H n) : HasFDerivAt i (ContinuousLinearMap.inl ℂ (H n) E) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_const p w)
  have he : (fun w => Db (F ∘ i) w v) =ᶠ[𝓝 z] (fun t => Db F t (v,0)) ∘ i := by
    filter_upwards [(hi z).continuousAt.eventually
      (h.eventually (by simp))] with w hw
    rw [Db,((hw.differentiableAt (by norm_num)).hasFDerivAt.comp w
      ((hi w).restrictScalars ℝ)).fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
      map_smul,Db,Function.comp_apply,ContinuousLinearMap.inl_apply]
  have hd := (smooth_Db h (v,0)).differentiableAt (by norm_num)
  change D (fun w => Db (F ∘ i) w v) z u = _
  unfold D
  rw [he.fderiv_eq,(hd.hasFDerivAt.comp z ((hi z).restrictScalars ℝ)).fderiv]
  simp only [levi,D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_restrictScalars',
    map_smul,ContinuousLinearMap.inl_apply]

theorem levi_joint {F : H n × E → ℂ} {y : H n × E}
    (h : ContDiffAt ℝ 2 F y) (u v : H n) :
    ContinuousAt (fun t : H n × E => levi (fun w => F (w,t.2)) t.1 u v) y := by
  have hd := ((smooth_Db h (v,0)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have ht (w : H n × E) := hd.clm_apply (continuousAt_const (y := w))
  have hc : ContinuousAt (fun t => levi F t (u,0) (v,0)) y :=
    ((ht (u,0)).sub (continuousAt_const.mul (ht (Complex.I • (u,(0 : E)))))).div_const _
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with t ht
  exact levi_slice ht u v

theorem hessian_joint {F : H n × E → ℝ} {y : H n × E}
    (h : ContDiffAt ℝ 2 F y) :
    ContinuousAt (fun t : H n × E => Strict.matrix (fun w => F (w,t.2)) t.1) y := by
  have h' := Complex.ofRealCLM.contDiff.comp_contDiffAt (x := y) h
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => levi_joint h' (OneOne.e i) (OneOne.e j)

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
