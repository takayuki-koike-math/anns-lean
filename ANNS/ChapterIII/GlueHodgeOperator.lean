module

public import ANNS.ChapterIII.FrameBaseMetric
public import ANNS.ChapterIII.MixedFormSpace

/-! # ANNS III.2.105. Passage from smooth symbols to global operators on nontrivial bundles -/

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

variable (F : Natural)

theorem Display.pull_symbol (a c : P.Display) (e : a.base ≤ c.base)
    (v : Local c.domain) :
    F.localOp (a.baseMetric g) (Bidegree.WithFrame.Connection.pull (a.substitution c e) v) =
      Bidegree.WithFrame.Connection.pull (a.substitution c e) (F.localOp (c.baseMetric g) v) := by
  apply Bidegree.evaluate_ext
  intro z hz
  let f := a.substitution c e
  have hp (w : Local c.domain) : evaluate a.domain z (Bidegree.WithFrame.Connection.pull f w) =
      back (Jacobian.hol (a.coords c) z) (evaluate c.domain (a.coords c z) w) :=
    f.pullForm_apply w hz
  rw [F.local_apply _ _ hz,hp,hp,F.local_apply _ _ (f.map hz)]
  exact symbol_change g F a.admitted c.admitted hz.1 (c.source (e (a.from_domain hz))) _

theorem Display.transform_symbol (a c : P.Display) (e : a.base ≤ c.base)
    (v : Column c.domain r) :
    F.column (a.baseMetric g) r (a.transform c e v) =
      a.transform c e (F.column (c.baseMetric g) r v) := by
  rw [a.transition_eq,a.transition_eq,transitionForm,F.matrix]
  congr 1
  funext i
  exact a.pull_symbol g F c e (v i)

/-- Action on actual bundle-valued forms, including the transition between frames. -/
def symbol (g : Fundamental.Metric b) (F : Natural) (P : Presentation A V r) (U : Opens X) : Module.End ℂ (P.MixedForm U) where
  toFun v := ⟨fun a ↦ F.column (a.val.baseMetric g) r (v.val a),by
    intro a c ha hc e
    change F.column (a.baseMetric g) r (v.val ⟨a,ha⟩) = _
    rw [P.mixed_change v a c ha hc e,a.transform_symbol]⟩
  map_add' v w := Subtype.ext (funext fun a ↦ map_add (F.column (a.val.baseMetric g) r) (v.val a) (w.val a))
  map_smul' z v := Subtype.ext (funext fun a ↦ map_smul (F.column (a.val.baseMetric g) r) z (v.val a))

theorem symbol_val (v : P.MixedForm U) (a : P.Inside U) (i : Fin r) :
    (symbol g F P U v).val a i = F.localOp (a.val.baseMetric g) (v.val a i) := rfl

theorem symbol_restrict (e : T ≤ U) (v : P.MixedForm U) :
    P.restrictMixed e (symbol g F P U v) = symbol g F P T (P.restrictMixed e v) := rfl

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
