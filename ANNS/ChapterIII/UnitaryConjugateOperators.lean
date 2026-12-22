module

public import ANNS.ChapterIII.UnitaryConjugate

/-! # ANNS III.2.124. Exchange of the two differential expressions, including their adjoints -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
open IsUnitaryFlat
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable (u : P.IsUnitaryFlat) (w : Q.IsUnitaryFlat) (h : P.Metric) (m : Q.Metric)


theorem hol_identity {a : P.Inside U} (ha : h.M a.val = 1)
    (v : P.MixedForm U) (i : Fin r) :
    (Hodge.hol h U v).val a i = onForms a.val.domain .hol (v.val a i) := by
  rw [hol_val,holOp_apply,Metric.Γ,ha,chern,map_one,op_identity,mul_zero,Matrix.zero_mulVec,
    add_zero]
  rfl

variable {B h m} {a : P.Inside U} {v v' : P.MixedForm U} {y y' : Q.MixedForm U}

theorem ConjugateAt.add (e : B.ConjugateAt a v y) (e' : B.ConjugateAt a v' y') :
    B.ConjugateAt a (v + v') (y + y') := by
  intro i
  exact (congrArg₂ (· + ·) (e i) (e' i)).trans (map_add _ _ _).symm

theorem ConjugateAt.star (e : B.ConjugateAt a v y) :
    B.ConjugateAt a (starE g P U v) (starE g Q U y) := by
  intro i
  rw [star_val,star_val,e i]
  exact star_cbar (a.val.baseMetric g) _

theorem ConjugateAt.anti (e : B.ConjugateAt a v y) (hb : m.M (B.display a.val) = 1) :
    B.ConjugateAt a (Hodge.anti P U v) (Hodge.hol m U y) := by
  intro i
  rw [hol_identity m (a := B.inside a) hb,e i]
  exact (cbar_partial .anti (v.val a i)).symm

theorem ConjugateAt.hol (e : B.ConjugateAt a v y) (ha : h.M a.val = 1) :
    B.ConjugateAt a (Hodge.hol h U v) (Hodge.anti Q U y) := by
  intro i
  rw [hol_identity h ha]
  change onForms a.val.domain .anti (y.val (B.inside a) i) = _
  rw [e i,cbar_partial]
  rfl

theorem ConjugateAt.adjoint (e : B.ConjugateAt a v y) (ha : h.M a.val = 1) :
    B.ConjugateAt a (antiDag g h U v) (holDag g Q U y) :=
  ((e.star g).hol ha).star g

theorem ConjugateAt.box (e : B.ConjugateAt a v y) (ha : h.M a.val = 1)
    (hb : m.M (B.display a.val) = 1) :
    B.ConjugateAt a (Hodge.box g h U v) (boxPrime g m U y) :=
  ((e.adjoint g ha).anti hb).add ((e.anti hb).adjoint g ha)

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
