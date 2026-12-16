module

public import ANNS.ChapterII.SingularEdgeClass

/-! # ANNS II.3.81. The canonical comparison on any open cover and agreement on good covers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}


def toTotal (hu : iSup U = ⊤) (G : Type u) [AddCommGroup G] (m : ℕ) :
    AlgebraicTopology.SingularCohomology X G m ≃ₗ[ℤ] Total (patches U) G m :=
  (Integral.SmallSingular.ordinaryOpenCoverEquiv X (sets U) (fun i ↦ (U i).isOpen)
    (covers hu) G m).trans (unionTotalEquiv (patches U) G m)

/-- The map on any cover. Its domain uses sections on the whole intersection,
including the case where distinct components carry different coefficients. -/
def toSingular (hu : iSup U = ⊤) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Hc (GX X G) U m →+ AlgebraicTopology.SingularCohomology X G m :=
  (toTotal hu G m).symm.toAddEquiv.toAddMonoidHom.comp (fromCover hu G m)

theorem toTotal_toSingular (hu : iSup U = ⊤) (z : Hc (GX X G) U m) :
    toTotal hu G m (toSingular hu G m z) = fromCover hu G m z :=
  (toTotal hu G m).apply_symm_apply _

def ordinaryClass (X : TopCat.{u}) (G : Type u) [AddCommGroup G] (m : ℕ)
    (a : SC (G := G) (SmallSingular.singular X) m) :=
  Integral.SimplicialCochains.ordinaryCohomologyEquiv (SmallSingular.singular X) G m
    (scClass G _ m a)

theorem ordinary_rep (z : AlgebraicTopology.SingularCohomology X G m) :
    ∃ a, ordinaryClass X G m a = z := by
  obtain ⟨y,rfl⟩ := (Integral.SimplicialCochains.ordinaryCohomologyEquiv
    (SmallSingular.singular X) G m).surjective z
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨a,rfl⟩

theorem toTotal_class (hu : iSup U = ⊤) (a : SC (G := G) (SmallSingular.singular X) m) :
    toTotal hu G m (ordinaryClass X G m a) =
      cls (patches U) G m (unionCycle (patches U) G m (restrict (union (patches U)).ι m a)) := by
  rw [toTotal, LinearEquiv.trans_apply,Integral.SmallSingular.ordinaryOpenCoverEquiv_apply,
    Integral.SmallSingular.ordinaryRestriction,ordinaryClass,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,pull_class]
  exact union_class (patches U) G m (restrict (union (patches U)).ι m a)

theorem good_edge (hu : iSup U = ⊤) (h : Good U)
    (w : Integral.CechComplexCoefficients.Cohomology (sets U) G m) :
    fromCover hu G m (nerveEquiv h.connected G m w) =
      Integral.SmallSingular.goodCoverConstantTotalEquiv X (sets U) G h m w := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ w
  change fromCover hu G m (cl _ (closed a)) = _
  rw [fromCover_cl]
  rfl

theorem toSingular_good (hu : iSup U = ⊤) (h : Good U) (z : Hc (GX X G) U m) :
    toSingular hu G m z = proposition_3_81_good hu h G m z := by
  obtain ⟨x,rfl⟩ := (singularToCech hu h G m).surjective z
  rw [proposition_3_81_good, LinearEquiv.symm_apply_apply]
  apply (toTotal hu G m).injective
  rw [toTotal_toSingular, singularToCech, LinearEquiv.trans_apply, good_edge hu h]
  exact Integral.SmallSingular.goodCoverCechEquiv_via_total X (sets U) G h m
    (Integral.SmallSingular.ordinaryRestriction X (sets U) G m x)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
