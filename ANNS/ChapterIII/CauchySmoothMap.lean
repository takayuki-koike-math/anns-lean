module

public import ANNS.ChapterIII.SliceWindows
public import ANNS.ChapterIII.CurrentWeights
public import ANNS.ChapterIII.LeviConjugate
public import ANNS.ChapterIII.VanishingProduct

/-! # ANNS III.2.114. The scalar right inverse on a smaller open set for smooth data -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open ANNS.ChapterII.CauchyOperator OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

def regionMap (e : V ≤ Ω) : Scalar Ω →ₗ[ℂ] Scalar V where
  toFun f := ofSmooth f.val (f.property.1.mono e)
  map_add' f g := by
    apply scalar_ext
    intro z hz
    simp only [ofSmooth,Submodule.coe_add,Submodule.coe_mk,Pi.add_apply,indicator_of_mem hz]
  map_smul' k f := by
    apply scalar_ext
    intro z hz
    simp only [ofSmooth,Submodule.coe_smul_of_tower,Submodule.coe_mk,Pi.smul_apply,
      RingHom.id_apply,indicator_of_mem hz]

theorem regionMap_eq (he : V ≤ Ω) (f : Scalar Ω) (hz : z ∈ V) :
    (regionMap he f).val =ᶠ[𝓝 z] f.val :=
  ofSmooth_eq _ (f.property.1.mono he) hz

theorem regionMap_partial (he : V ≤ Ω) (i : Fin n) (f : Scalar Ω) :
    regionMap he (partialOp (direction Ω) .anti i f) =
      partialOp (direction V) .anti i (regionMap he f) := by
  apply scalar_ext
  intro z hz
  rw [(regionMap_eq he _ hz).self_of_nhds,partial_anti _ _ hz,
    partial_anti _ _ (he hz),Levi.Db_congr (regionMap_eq he f hz)]

namespace Window

variable (c : Window Ω V)

def localized (f : Scalar Ω) : Test Ω := weighted f.val f.property.1 c.χ

theorem localized_apply (f : Scalar Ω) (z : H n) : c.localized f z = f.val z * c.χ z := rfl

def onSmooth (i : Fin n) : Scalar Ω →ₗ[ℂ] Scalar V where
  toFun f := ofSmooth (solveOne i (c.localized f)) (solveOne_smooth i
    (c.localized f).contDiff (c.localized f).hasCompactSupport).contDiffOn
  map_add' f g := by
    apply scalar_ext
    intro z hz
    rw [(ofSmooth_eq _ _ hz).self_of_nhds,Submodule.coe_add,Pi.add_apply,
      (ofSmooth_eq _ _ hz).self_of_nhds,(ofSmooth_eq _ _ hz).self_of_nhds]
    have he : ⇑(c.localized (f+g)) = (⇑(c.localized f) + ⇑(c.localized g)) := by
      funext x
      simp [localized_apply,add_mul]
    rw [he,solveOne_add i (c.localized f).contDiff (c.localized f).hasCompactSupport
      (c.localized g).contDiff (c.localized g).hasCompactSupport]
  map_smul' k f := by
    apply scalar_ext
    intro z hz
    change (ofSmooth _ _).val z = k * (ofSmooth _ _).val z
    rw [(ofSmooth_eq _ _ hz).self_of_nhds,(ofSmooth_eq _ _ hz).self_of_nhds]
    have he : ⇑(c.localized (k • f)) = k • ⇑(c.localized f) := by
      funext x
      simp [localized_apply,mul_assoc]
    rw [he,solveOne_smul]

theorem onSmooth_eq (i : Fin n) (f : Scalar Ω) (hz : z ∈ V) :
    (c.onSmooth i f).val =ᶠ[𝓝 z] solveOne i (c.localized f) :=
  ofSmooth_eq _ (solveOne_smooth i (c.localized f).contDiff (c.localized f).hasCompactSupport).contDiffOn hz

theorem smooth_cancel (i : Fin n) (f : Scalar Ω) :
    partialOp (direction V) .anti i (c.onSmooth i f) = regionMap c.le f := by
  apply scalar_ext
  intro z hz
  rw [partial_anti _ _ hz,Levi.Db_congr (c.onSmooth_eq i f hz),
    Db_solveOne i (c.localized f).contDiff (c.localized f).hasCompactSupport,localized_apply,
    c.one z hz,mul_one,(regionMap_eq c.le f hz).self_of_nhds]

theorem smooth_commute (hij : i ≠ j) (f : Scalar Ω) :
    partialOp (direction V) .anti j (c.onSmooth i f) =
      c.onSmooth i (partialOp (direction Ω) .anti j f) := by
  apply scalar_ext
  intro z hz
  rw [partial_anti _ _ hz,Levi.Db_congr (c.onSmooth_eq i f hz),
    solveOne_Db i (c.localized f).contDiff (c.localized f).hasCompactSupport,
    (c.onSmooth_eq i _ hz).self_of_nhds]
  apply solveOne_congr
  intro w
  let y := z + w • e i
  change Db (c.localized f) y (e j) = c.localized _ y
  rw [localized_apply]
  by_cases hy : y ∈ Ω
  · change Db (fun t ↦ f.val t * c.χ t) y (e j) = _
    rw [Levi.Db_mul (scalar_diff f hy) (c.χ.contDiff.differentiable (by simp) y),
      c.flat hij z hz w,mul_zero,add_zero,partial_anti j f hy]
  have he := notMem_tsupport_iff_eventuallyEq.mp
    (show y ∉ tsupport (c.localized f) from fun h ↦ hy ((c.localized f).tsupport_subset h))
  rw [Levi.Db_congr he]
  simp [Db,c.χ.zero_on_compl hy,Pi.zero_def]

end Window

end ANNS.ChapterIII.LocalDolbeault
