module

public import ANNS.ChapterI.ContinuationScalar

/-! # Read the sorted multi-index expansion against a genuine symmetric Hessian
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.ScalarPrincipal
open SmoothFields SmoothPartials CoordinatePDE EllipticLocal

variable {n r : ℕ} {A : Coefficients n r 2} {x : Chart n} {U : Set (Chart n)}
    {f : Chart n → EllipticLocal.Fiber r}

theorem first_projection (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (q : Fin r) (i : Fin n) :
    diff [i] (fun y ↦ f y q) x = fderiv ℝ f x (Pi.basisFun ℝ (Fin n) i) q := by
  let L : EllipticLocal.Fiber r →L[ℝ] ℂ := ContinuousLinearMap.proj q
  change fderiv ℝ (L ∘ f) x _ = _
  rw [fderiv_comp _ L.differentiableAt ((hf x hx).contDiffAt (ho.mem_nhds hx) |>.differentiableAt
    (by simp)),ContinuousLinearMap.fderiv]
  rfl

theorem second_projection (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (q : Fin r) (i j : Fin n) :
    diff [i,j] (fun y ↦ f y q) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j) q := by
  let L : (Chart n →L[ℝ] EllipticLocal.Fiber r) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj q).comp
      (ContinuousLinearMap.apply ℝ (EllipticLocal.Fiber r) (Pi.basisFun ℝ (Fin n) j))
  have he : diff [j] (fun y ↦ f y q) =ᶠ[𝓝 x] L ∘ fderiv ℝ f :=
    (ho.eventually_mem hx).mono fun _ hy ↦ first_projection ho hy hf q j
  have hd := ((hf x hx).contDiffAt (ho.mem_nhds hx)).fderiv_right (m := 1) (by simp)
  change fderiv ℝ (diff [j] (fun y ↦ f y q)) x (Pi.basisFun ℝ (Fin n) i) = _
  rw [he.fderiv_eq,fderiv_comp _ L.differentiableAt
    (hd.differentiableAt one_ne_zero),ContinuousLinearMap.fderiv]
  rfl

theorem evaluated (ho : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hs : NegativeScalar A x) (o p q : Fin r) :
    systemEntry A p q (fun y ↦ f y q) x =
      layer A [] x p q * f x q +
      (∑ i,layer A [i] x p q * fderiv ℝ f x (Pi.basisFun ℝ (Fin n) i) q) +
      (if p = q then -(∑ i,∑ j,(leading A o x i j : ℂ) *
        fderiv ℝ (fderiv ℝ f) x (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j) q) else 0) := by
  let H := fun i j ↦ fderiv ℝ (fderiv ℝ f) x (Pi.basisFun ℝ (Fin n) i) (Pi.basisFun ℝ (Fin n) j) q
  have he (i j) : H i j = H j i := congrFun (((hf x hx).contDiffAt
    (ho.mem_nhds hx)).isSymmSndFDerivAt (by simp) (Pi.basisFun ℝ (Fin n) i)
      (Pi.basisFun ℝ (Fin n) j)) q
  unfold systemEntry
  rw [layer_split A (fun w ↦ diff w (fun y ↦ f y q) x)]
  simp only [diff_nil,first_projection ho hx hf,second_projection ho hx hf]
  congr 1
  rw [contract A x p q H he]
  by_cases hp : p = q <;> simp [diag hs o,hp,H]

end ANNS.ScalarPrincipal
