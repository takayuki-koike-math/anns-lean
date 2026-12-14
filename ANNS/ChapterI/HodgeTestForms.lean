module

public import ANNS.ChapterI.HodgeSupport
public import ANNS.ChapterI.BundleFlatComplex

/-! # ANNS I.8.63 — restriction of bundle operators to compactly supported forms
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

attribute [local instance] altGroup


abbrev Tests (p : ℕ) := (A.formCover (Fin p)).compactSections

variable {A} [T2Space M]

def Operator.tests (P : Operator A p q m) : Tests A p →ₗ[ℂ] Tests A q where
  toFun x := ⟨P.map x.val,testOn_univ.mp (P.test (testOn_univ.mpr x.property))⟩
  map_add' x y := Subtype.ext (P.map.map_add x.val y.val)
  map_smul' c x := Subtype.ext (P.map.map_smul c x.val)

variable (Γ : Atlas A)

/-- Zero curvature stated on the differential complex, independently of the frame. -/
def Flat : Prop := ∀ p (u : Forms A p),
  (derivative A Γ (p+1)).map ((derivative A Γ p).map u) = 0

omit [T2Space M] in
theorem flat_of_parallel (hΓ : ParallelFrames A Γ) : Flat Γ :=
  fun _ u ↦ smoothD_square_parallel A Γ hΓ u

theorem tests_square (hΓ : Flat Γ) (p : ℕ) (u : Tests A p) :
    (derivative A Γ (p+1)).tests ((derivative A Γ p).tests u) = 0 :=
  Subtype.ext (hΓ p u.val)

end ANNS.Hodge
