module

public import ANNS.ChapterI.HodgeSupport
public import ANNS.ChapterI.EllipticCoordinateDescent

/-! # An operator specified in compatible frames is automatically complex-linear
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
    [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ) (Fin r → ℂ) B)
    {p q t m l : ℕ}

attribute [local instance] modelGroup modelReal modelComplex oneGroup oneReal oneComplex

attribute [local instance] altGroup


def realizeOperator (R : A.Index → System n (rank n r p) (rank n r q) m)
    (hr : ∀ j,(R j).Smooth (A.chart j).target)
    (h : ∀ f : Forms A p,∃ g : Forms A q,∀ j,EqOn ((A.formCover (Fin q)).coordinateValue g j)
      ((R j).act ((A.formCover (Fin p)).coordinateValue f j)) (A.chart j).target) :
    Operator A p q m where
  matrix := R
  smooth := hr
  map :=
    { toFun f := (h f).choose
      map_add' f g := by
        apply (A.formCover (Fin q)).coordinates_ext
        intro j y hy
        refine ((h (f+g)).choose_spec j hy).trans ?_
        have he := System.act_add (A.chart j).open_target (hr j)
          ((A.formCover (Fin p)).coordinateValue_smooth f j)
          ((A.formCover (Fin p)).coordinateValue_smooth g j) hy
        rw [Pi.add_apply,← (h f).choose_spec j hy,← (h g).choose_spec j hy] at he
        exact he
      map_smul' c f := by
        apply (A.formCover (Fin q)).coordinates_ext
        intro j y hy
        refine ((h (c • f)).choose_spec j hy).trans ?_
        have he := System.act_smul (A.chart j).open_target (hr j)
          ((A.formCover (Fin p)).coordinateValue_smooth f j) c hy
        rw [Pi.smul_apply,← (h f).choose_spec j hy] at he
        exact he }
  apply f := (h f).choose_spec

end ANNS.Hodge
