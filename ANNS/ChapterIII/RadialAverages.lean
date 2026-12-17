module

public import ANNS.ChapterIII.CoordinateDirections
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # ANNS III.2.22. Weighted integral along the radial segment -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

open MeasureTheory

variable {b : H n} (h : StarConvex ℝ b (U : Set (H n)))

def path (b z : H n) (t : ℝ) := b + t • (z - b)

include h in
theorem path_mem (hx : x ∈ U) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    path b x t ∈ U := by
  rw [uIcc_of_le zero_le_one] at ht
  have he : path b x t = (1 - t) • b + t • x := by
    rw [path,sub_smul,one_smul,smul_sub]
    abel
  rw [he]
  exact h hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

def integrand (b : H n) (k : ℕ) (f : Scalar U) (z : H n) (t : ℝ) :=
  t^k • f.val (path b z t)

include h in
theorem integrand_smooth (k : ℕ) (f : Scalar U) :
    ContDiffOn ℝ ∞ (integrand b k f).uncurry ((U : Set _) ×ˢ uIcc (0 : ℝ) 1) := by
  exact (contDiffOn_snd.pow k).smul (f.property.1.comp
    (contDiffOn_const.add (contDiffOn_snd.smul (contDiffOn_fst.sub contDiffOn_const)))
    (fun _ hz ↦ path_mem h hz.1 hz.2))

include h in
theorem integrable (k : ℕ) (f : Scalar U) (hx : x ∈ U) :
    IntervalIntegrable (integrand b k f x) MeasureTheory.volume 0 1 :=
  ((integrand_smooth h k f).continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ ht ↦ ⟨hx,ht⟩)).intervalIntegrable

def mean (k : ℕ) : Module.End ℂ (Scalar U) where
  toFun f := ofSmooth (fun z ↦ ∫ t in (0 : ℝ)..1, integrand b k f z t)
    ((integrand_smooth h k f).parametric_intervalIntegral U.isOpen)
  map_add' f g := by
    apply scalar_ext
    intro z hz
    change _ = (ofSmooth _ _).val z + (ofSmooth _ _).val z
    rw [(ofSmooth_eq _ _ hz).eq_of_nhds,(ofSmooth_eq _ _ hz).eq_of_nhds,
      (ofSmooth_eq _ _ hz).eq_of_nhds,← intervalIntegral.integral_add
        (integrable h k f hz) (integrable h k g hz)]
    apply intervalIntegral.integral_congr
    intro t _
    exact smul_add _ (f.val _) (g.val _)
  map_smul' c f := by
    apply scalar_ext
    intro z hz
    change _ = c • (ofSmooth _ _).val z
    rw [(ofSmooth_eq _ _ hz).eq_of_nhds,(ofSmooth_eq _ _ hz).eq_of_nhds,
      ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    exact smul_comm (t^k) c (f.val _)

theorem mean_eq (k : ℕ) (f : Scalar U) (hx : x ∈ U) :
    (mean h k f).val =ᶠ[𝓝 x] fun z ↦ ∫ t in (0 : ℝ)..1, integrand b k f z t :=
  ofSmooth_eq _ ((integrand_smooth h k f).parametric_intervalIntegral U.isOpen) hx

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
