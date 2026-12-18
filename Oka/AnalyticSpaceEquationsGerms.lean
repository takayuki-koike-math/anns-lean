module

public import Oka.AnalyticSpaceEquationsIdeal

/-! Identification of the local ring of the simultaneous zero space with the quotient by the germs of the prescribed functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Coordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence
variable {W X Y Z : AnalyticSpace}
variable {I J : Type} [Fintype I] [Fintype J]

variable (s : I → Coeff Y.R ⊤) (x : (zeroIdeal s).space)

abbrev zeroBase := (zeroIdeal s).inclusion.base x

def spanGerms (y : Y) : Ideal (Y.LocalRing y) :=
  Ideal.span (Set.range (fun i => global Y.R y (s i)))

theorem kernel_zero :
    RingHom.ker ((zeroIdeal s).inclusion.stalkMap x) = spanGerms s (zeroBase s x) :=
  ((zeroIdeal s).kernel x).trans (zero_stalk s _)

def quotientGerms :
    (Y.LocalRing (zeroBase s x) ⧸ spanGerms s (zeroBase s x)) ≃+*
      (zeroIdeal s).space.LocalRing x :=
  (Ideal.quotEquivOfEq (kernel_zero s x).symm).trans
    (RingHom.quotientKerEquivOfSurjective ((zeroIdeal s).immersion.onto x))

theorem quotientGerms_mk (w : Y.LocalRing (zeroBase s x)) :
    quotientGerms s x (Ideal.Quotient.mk _ w) = (zeroIdeal s).inclusion.stalkMap x w := by
  unfold quotientGerms
  rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk]
  rfl

theorem quotientGerms_scalar (z : ℂ) :
    quotientGerms s x (Ideal.Quotient.mk _ (Y.scalarAt (zeroBase s x) z)) =
      (zeroIdeal s).space.scalarAt x z :=
  (quotientGerms_mk s x _).trans ((zeroIdeal s).inclusion.scalar x z)
end Oka.Grauert.AnalyticSpace.Coordinates
