module

public import ANNS.ChapterIII.ChernConnection

/-! # ANNS III.2.20. The (1,0) part of D on arbitrary forms and the three formulas in (147). -/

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

open Bidegree.WithFrame.Connection

namespace Metric

variable {P} (h : P.Metric)

theorem change_hol (a b : P.Display) (e : a.base ≤ b.base) (v : Column b.domain r) :
    holOp (h.Γ a) (a.transform b e v) =
      a.transform b e (holOp (h.Γ b) v) := by
  rw [a.transition_eq b e,a.transition_eq b e]
  exact holOp_change (G := a.transitionMatrix b e) (a.transition_hol b e) _ (h.gauge a b e) v

def partialH (U : Opens X) (p q : ℕ) : P.Form U p q →ₗ[ℂ] P.Form U (p+1) q where
  toFun v := ⟨fun a ↦ holOp (h.Γ a.val) (v.val a),by
    intro a b ha hb e
    change holOp (h.Γ a) (v.val ⟨a,ha⟩) = a.transform b e (holOp (h.Γ b) (v.val ⟨b,hb⟩))
    rw [Form.change v a b ha hb e,h.change_hol],
    fun a ha ↦ holOp_degree (h.gamma_type a) (v.property.2 a ha)⟩
  map_add' v w := Subtype.ext (funext fun a ↦ (holOp (h.Γ a.val)).map_add (v.val a) (w.val a))
  map_smul' c v := Subtype.ext (funext fun a ↦ (holOp (h.Γ a.val)).map_smul c (v.val a))

theorem partial_restrict (e : T ≤ U) (v : P.Form U p q) :
    P.restrictForm (p+1) q e (h.partialH U p q v) = h.partialH T p q (P.restrictForm p q e v) :=
  rfl

theorem formula_147_matrix (a : P.Display) :
    (h.connection.localOp a).matrix =
      includeM a.domain r (h.M a)⁻¹ * opMatrix .hol (h.matrix a) :=
  h.matrix_eq a

theorem formula_147_D (v : P.MixedForm U) (a : P.Inside U) :
    (h.connection.D U v).val a = exterior a.val.domain r (v.val a) + h.Γ a.val *ᵥ v.val a := by
  rw [Connection.D_apply,h.matrix_eq]

theorem formula_147 (v : P.Form U p q) (a : P.Inside U) :
    (h.partialH U p q v).val a = includeM a.val.domain r (h.M a.val)⁻¹ *ᵥ
      component a.val.domain r .hol (h.matrix a.val *ᵥ v.val a) :=
  Bidegree.WithFrame.Connection.formula_147 (h.unit _) _

theorem decomposition (v : P.Form U p q) :
    h.connection.D U (P.asMixed U p q v) =
      P.asMixed U (p+1) q (h.partialH U p q v) + P.asMixed U p (q+1) (P.dbar U p q v) := by
  apply Subtype.ext
  funext a
  change operate (h.connection.localOp a.val).matrix (v.val a) =
    holOp (h.Γ a.val) (v.val a) + component a.val.domain r .anti (v.val a)
  rw [h.matrix_eq,operate_decomp]
  rfl

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
