module

public import ANNS.ChapterIII.BundleStar
public import ANNS.ChapterIII.ChernHolomorphicDifferential

/-! # ANNS III.2.105. The two Chern differentials as operators on the full mixed form space -/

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


def anti (P : Presentation A V r) (U : Opens X) : Module.End ℂ (P.MixedForm U) where
  toFun v := ⟨fun a ↦ WithFrame.component a.val.domain r .anti (v.val a),by
    intro a c ha hc e
    change WithFrame.component a.domain r .anti (v.val ⟨a,ha⟩) = _
    rw [P.mixed_change v a c ha hc e,a.transform_anti]⟩
  map_add' v w := Subtype.ext (funext fun a ↦
    (WithFrame.component a.val.domain r .anti).map_add (v.val a) (w.val a))
  map_smul' z v := Subtype.ext (funext fun a ↦
    (WithFrame.component a.val.domain r .anti).map_smul z (v.val a))

variable {P U} (h : P.Metric)

def hol (h : P.Metric) (U : Opens X) : Module.End ℂ (P.MixedForm U) where
  toFun v := ⟨fun a ↦ holOp (h.Γ a.val) (v.val a),by
    intro a c ha hc e
    change holOp (h.Γ a) (v.val ⟨a,ha⟩) = _
    rw [P.mixed_change v a c ha hc e,h.change_hol]⟩
  map_add' v w := Subtype.ext (funext fun a ↦ (holOp (h.Γ a.val)).map_add (v.val a) (w.val a))
  map_smul' z v := Subtype.ext (funext fun a ↦ (holOp (h.Γ a.val)).map_smul z (v.val a))

theorem anti_val (v : P.MixedForm U) (a : P.Inside U) :
    (anti P U v).val a = WithFrame.component a.val.domain r .anti (v.val a) := rfl

theorem hol_val (v : P.MixedForm U) (a : P.Inside U) :
    (hol h U v).val a = holOp (h.Γ a.val) (v.val a) := rfl

theorem anti_typed (v : P.Form U p q) :
    anti P U (P.asMixed U p q v) = P.asMixed U p (q+1) (P.dbar U p q v) := rfl

theorem hol_typed (v : P.Form U p q) :
    hol h U (P.asMixed U p q v) = P.asMixed U (p+1) q (h.partialH U p q v) := rfl

theorem mixed_decomposition (U : Opens X) :
    h.connection.D U = hol h U + anti P U := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext a
  change operate (h.connection.localOp a.val).matrix (v.val a) =
    holOp (h.Γ a.val) (v.val a) + WithFrame.component a.val.domain r .anti (v.val a)
  rw [h.matrix_eq,operate_decomp]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
