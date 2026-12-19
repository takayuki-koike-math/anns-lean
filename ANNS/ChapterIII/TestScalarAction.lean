module

public import ANNS.ChapterIII.FibreEvaluation

/-! # ANNS III.2.107. Smooth scalar multiplication preserves bidegree and compact support -/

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

open scoped InnerProductSpace

variable {f : X → ℂ}

def scalarTest (hf : P.SmoothOn ⊤ f) (p q : ℕ) : Module.End ℂ (Tests P p q) where
  toFun v := ⟨hf.form.wedge v.val,by
    refine ⟨?_,?_⟩
    · intro a ha i
      have ht := WithFrame.Connection.wedge_degree (scalar_degree (hf.read ⟨a,ha⟩))
        (test_degree v a ha i)
      simp only [zero_add] at ht
      exact ht
    obtain ⟨K,hk,hv⟩ := test_compact v
    refine ⟨K,hk,fun a z hz ↦ ?_⟩
    rw [multiple_values,hv a z hz,smul_zero]⟩
  map_add' u v := by
    apply Subtype.ext
    apply Subtype.ext
    funext a i
    exact mul_add (hf.form.val a) (u.val.val a i) (v.val.val a i)
  map_smul' c v := by
    apply Subtype.ext
    apply Subtype.ext
    funext a i
    change hf.form.val a * (c • v.val.val a i) = c • (hf.form.val a * v.val.val a i)
    rw [mul_smul_comm]

theorem scalarTest_val (hf : P.SmoothOn ⊤ f) (v : Tests P p q) :
    (scalarTest hf p q v).val = hf.form.wedge v.val := rfl

theorem scalarTest_point (hf : P.SmoothOn ⊤ f) (v : Tests P p q) (x : X) :
    atFibre g h p q x (scalarTest hf p q v) = f x • atFibre g h p q x v := by
  have he (w : Tests P p q) :
      ⟪atFibre g h p q x w,atFibre g h p q x (scalarTest hf p q v)⟫_ℂ =
      ⟪atFibre g h p q x w,f x • atFibre g h p q x v⟫_ℂ := by
    rw [inner_smul_right,atFibre_inner,atFibre_inner,scalarTest_val,point_multiple]
  apply ext_inner_left ℂ
  exact fun y ↦ (atFibre_dense g h p q x).induction_on y
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
