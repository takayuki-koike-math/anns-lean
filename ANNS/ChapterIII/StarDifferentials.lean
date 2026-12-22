module

public import ANNS.ChapterIII.InverseStarColumns
public import ANNS.ChapterIII.MixedFormSupport

/-! # ANNS III.2.105. The candidate adjoints and their differential Green identities on all mixed forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

/-- Candidate for the formal adjoint of the Dolbeault operator. -/
def antiDag (g : Fundamental.Metric b) (h : P.Metric) (U : Opens X) :
    Module.End ℂ (P.MixedForm U) :=
  (starE g P U).comp ((hol h U).comp (starE g P U))

/-- Candidate for the formal adjoint of the (1,0)-part of the Chern connection.
The bundle metric h does not enter this differential expression. -/
def holDag (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :
    Module.End ℂ (P.MixedForm U) :=
  (starE g P U).comp ((anti P U).comp (starE g P U))

theorem Supported.antiDag {v : P.MixedForm U} (hv : Supported v K) (hk : IsClosed K) :
    Supported (Hodge.antiDag g h U v) K :=
  Supported.symbol g (Supported.hol h (Supported.symbol g hv Natural.star) hk) Natural.star

theorem Supported.holDag {v : P.MixedForm U} (hv : Supported v K) (hk : IsClosed K) :
    Supported (Hodge.holDag g P U v) K :=
  Supported.symbol g ((Supported.symbol g hv Natural.star).anti hk) Natural.star

theorem hol_green (u v : P.MixedForm U) (a : P.Inside U) :
    (part .hol (h.pair (unstarE g P U u) v)).val a =
      -(h.pair (starE g P U (antiDag g h U u)) v).val a +
        (h.pair (starE g P U u) (anti P U v)).val a := by
  change onForms a.val.domain .hol (pairing (includeM _ _ (h.M a.val))
    (Natural.unstar.column (a.val.baseMetric g) r (u.val a)) (v.val a)) = _
  rw [mixed_hol_product (a.val.baseMetric g) (h.unit a.val),sign_unstar,
    hol_unstar _ (chern_type _),contracted_neg]
  rfl

theorem anti_green (u v : P.MixedForm U) (a : P.Inside U) :
    (part .anti (h.pair (unstarE g P U u) v)).val a =
      -(h.pair (starE g P U (holDag g P U u)) v).val a +
        (h.pair (starE g P U u) (hol h U v)).val a := by
  change onForms a.val.domain .anti (pairing (includeM _ _ (h.M a.val))
    (Natural.unstar.column (a.val.baseMetric g) r (u.val a)) (v.val a)) = _
  rw [mixed_anti_product (a.val.baseMetric g) (h.unit a.val) (h.hermitian a.val),
    sign_unstar,anti_unstar,contracted_neg]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
