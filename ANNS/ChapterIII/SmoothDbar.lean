module

public import ANNS.ChapterIII.SmoothRestriction
public import ANNS.ChapterI.BundleCoordinateDerivative

/-! # ANNS III.1, p.365. The continuous Dolbeault operator on the actual smooth space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

attribute [local instance] loc

open SmoothFunctions Topology

variable (K : CompactCover (V : Set (H n))) (hK : K.CoversLocally)

open OneOne Wirtinger

def realPartialLM (v : H n) : Module.End ℂ (Space V.isOpen K) where
  toFun f := ⟨(V : Set (H n)).indicator (fun x ↦ fderiv ℝ f.val x v),
    ((f.property.1.fderiv_of_isOpen V.isOpen (m := ∞) (by simp)).clm_apply
      (g := fun _ ↦ v) contDiffOn_const).congr (fun x hx ↦ indicator_of_mem hx _),
    fun _ hx ↦ indicator_of_notMem hx _⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ (V : Set (H n))
    · simp only [indicator_of_mem hx, Submodule.coe_add,Pi.add_apply]
      exact DFunLike.congr_fun (map_add (fderivEvaluation V.isOpen K x hx) f g) v
    · simp [hx]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ (V : Set (H n))
    · simp only [indicator_of_mem hx, Submodule.coe_smul_of_tower,Pi.smul_apply,RingHom.id_apply]
      exact DFunLike.congr_fun (map_smul (fderivEvaluation V.isOpen K x hx) c f) v
    · simp [hx]

theorem realPartialLM_apply (v : H n) (f : Space V.isOpen K) {x : H n} (hx : x ∈ V) :
    (realPartialLM K v f).val x = fderiv ℝ f.val x v :=
  indicator_of_mem hx (fun y ↦ fderiv ℝ f.val y v)

def realPartial (h : K.CoversLocally) (v : H n) : Space V.isOpen K →L[ℂ] Space V.isOpen K where
  toLinearMap := realPartialLM K v
  cont := by
    apply continuous_of_evaluations V.isOpen V.isOpen K K h h
    intro x hx
    simp only [realPartialLM_apply K _ _ hx]
    exact (fderivEvaluation V.isOpen K x hx).continuous.clm_apply continuous_const

/-- The target is the n smooth coefficients in the standard (0,1)-frame. -/
def dbar (h : K.CoversLocally) : Space V.isOpen K →L[ℂ] (Fin n → Space V.isOpen K) :=
  ContinuousLinearMap.pi fun i ↦
    (2:ℂ)⁻¹ • (realPartial K h (e i) + I • realPartial K h (I • e i))

theorem dbar_apply (h : K.CoversLocally) (f : Space V.isOpen K) (i : Fin n)
    {x : H n} (hx : x ∈ V) : (dbar K h f i).val x = Db f.val x (e i) := by
  change (2:ℂ)⁻¹ * ((realPartialLM K (e i) f).val x +
    I * (realPartialLM K (I • e i) f).val x) = _
  rw [realPartialLM_apply K _ _ hx,realPartialLM_apply K _ _ hx,Db,div_eq_mul_inv,mul_comm]

end ANNS.ChapterIII.Holomorphic
