module

public import ANNS.ChapterII.GeometricDescentCore

/-! # ANNS II.3.103. Smoothness of the native bundle from the entries on the overlap alone. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open CousinData.Vector (Model asOperator)
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]

theorem smooth_value (a : (Functions.smooth 𝓘(ℝ,H) S).ring U)
    (f : S → ℂ) (hf : ∀ x : U, a.val x = f x.val) (x : S) (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ f x := by
  obtain ⟨V,hv,k,l,hl⟩ := a.property ⟨x,hx⟩
  have hc : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ l x := (hl ⟨x,hv⟩).1
  apply hc.congr_of_eventuallyEq
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  exact (hf (k ⟨y,hy⟩)).symm.trans (hl ⟨y,hy⟩).2.symm

abbrev smoothRing (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] := Functions.smooth 𝓘(ℝ,H) S

def asReal (r : ℕ) :
    (Fin r → Fin r → ℂ) →L[ℝ] Model r →L[ℝ] Model r :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Model r) (Model r) ℝ ℝ).comp
    (((Matrix.ofLinearEquiv ℂ).trans (asOperator r)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ)

theorem smooth_change (g : GLr (X := space (smoothRing H S)) r U) :
    ContMDiffOn 𝓘(ℝ,H) 𝓘(ℝ,Model r →L[ℝ] Model r) ∞
      (fun x ↦ (asOperator r (evaluateOn (smoothRing H S) g x).val).restrictScalars ℝ) U := by
  intro x hx
  let F : S → Fin r → Fin r → ℂ := fun x i j ↦ (evaluateOn (smoothRing H S) g x).val i j
  have hs : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,Fin r → Fin r → ℂ) ∞ F x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    apply smooth_value (H := H) (U := U) (g.val i j) _ _ _ hx
    intro z
    unfold F
    rw [evaluateOn_mem g z.property]
    rfl
  exact ((asReal r).contMDiff.contMDiffAt.comp x hs).contMDiffWithinAt

variable (A : Cocycle (space (smoothRing H S)) r)

instance smoothBundle : ContMDiffVectorBundle ∞ (Model r) (Fiber A) 𝓘(ℝ,H) where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    apply (smooth_change (A.matrix j i)).mono (show
      ((core A).localTriv i).baseSet ∩ ((core A).localTriv j).baseSet ⊆
        (A.U j ⊓ A.U i : Opens S) from fun _ hx ↦ hx.symm) |>.congr
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    have hr := congrArg (fun L : Model r →L[ℝ] Model r ↦ L v)
      (ANNS.ComplexBundle.coordChange_restrict ((core A).localTriv i) ((core A).localTriv j) hx)
    exact hr.symm.trans ((core A).localTriv_coordChange_eq i j hx v)

end ANNS.ChapterII.Ringed.GeometricDescent
