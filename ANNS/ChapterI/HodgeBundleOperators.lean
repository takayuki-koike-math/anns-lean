module

public import ANNS.ChapterI.HodgeInducedPair
public import ANNS.ChapterI.PrincipalSymbolIndependence

/-! # Operators between different degrees of bundle-valued differential forms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials BundleConnection SmoothBundle.CoordinateCover

open scoped Bundle ComplexConjugate
variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex


local instance altGroup : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := Chart n) B (Fin p) x) :=
  fun _ ↦ inferInstance

structure Operator (p q m : ℕ) where
  map : Forms A p →ₗ[ℂ] Forms A q
  matrix : A.Index → System n (rank n r p) (rank n r q) m
  smooth : ∀ j,(matrix j).Smooth (A.chart j).target
  apply : ∀ f j,EqOn ((A.formCover (Fin q)).coordinateValue (map f) j)
    ((matrix j).act ((A.formCover (Fin p)).coordinateValue f j)) (A.chart j).target

def derivative (Γ : Atlas A) (p : ℕ) : Operator A p (p+1) 1 where
  map := smoothDLM A Γ
  matrix j := connectionMatrix p (Γ.matrix j)
  smooth j := connectionMatrix_smooth p (Γ.smooth j)
  apply f j y hy := by
    let C := A.formCover (Fin p)
    let D := A.formCover (Fin (p+1))
    have he : coordinate A (C.glue f) j =ᶠ[𝓝 y]
        (fun z ↦ (encode n r p).symm (C.coordinateValue f j z)) := by
      filter_upwards [(A.chart j).open_target.mem_nhds hy] with z hz
      exact coordinate_eq_model A f j hz
    have hd := ((C.coordinateValue_smooth f j).differentiableOn (by simp)).differentiableAt
      ((A.chart j).open_target.mem_nhds hy)
    rw [connectionMatrix_act _ hd]
    apply (encode n r (p+1)).symm.injective
    have ha := smoothD_coordinate A Γ f j hy
    rw [coordinate_eq_model A _ j hy] at ha
    refine ha.trans ?_
    rw [ContinuousLinearEquiv.symm_apply_apply]
    unfold localD ConnectionForms.covariantExterior extDeriv
    rw [he.fderiv_eq,he.eq_of_nhds]

namespace Operator

variable {A}

def comp (Q : Operator A q t l) (P : Operator A p q m) : Operator A p t (m+l) where
  map := Q.map.comp P.map
  matrix j := (Q.matrix j).comp (P.matrix j)
  smooth j := (Q.smooth j).comp (P.smooth j)
  apply f j := (Q.apply (P.map f) j).trans
    (((Q.matrix j).locality (A.chart j).open_target (P.apply f j)).trans
      (System.comp_act (A.chart j).open_target (Q.smooth j) (P.smooth j)
        ((A.formCover (Fin p)).coordinateValue_smooth f j)).symm)

def plus (P Q : Operator A p q m) : Operator A p q m where
  map := P.map + Q.map
  matrix j := (P.matrix j).plus (Q.matrix j)
  smooth j := (P.smooth j).plus (Q.smooth j)
  apply f j y hy := by
    rw [System.plus_act,Pi.add_apply,← P.apply f j hy,← Q.apply f j hy]
    rfl

end Operator

end ANNS.Hodge
