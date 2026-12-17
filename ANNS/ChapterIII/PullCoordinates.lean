module

public import ANNS.ChapterIII.PullValues

/-! # ANNS III.2.22. Local expressions for the pulled-back real form -/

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

variable {X Y : TopCat.{0}}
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

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable {B : Atlas Y} {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation B W s)
    {F : Y ⟶ X} (hF : B.Regular A F) {y : Y}

namespace PullForms

open Display

variable {P Q} (v : P.RealForms U k) (a : Q.Display) (b : P.Inside U)
    (e : MapsTo F a.base b.val.base)

def expression (hF : B.Regular A F) (v : P.RealForms U k) (a : Q.Display)
    (b : P.Inside U) (e : MapsTo F a.base b.val.base) :=
  Connection.pull (along_substitution hF a b.val e) (v.val b)

theorem expression_real :
    cbar a.domain (expression hF v a b e) = expression hF v a b e := by
  rw [expression,← pull_bar,(v.property.2 b).2]

theorem expression_degree : expression hF v a b e ∈ totalDegree a.domain k := by
  let h := along_substitution hF a b.val e
  have H : totalDegree b.val.domain k ≤ (totalDegree a.domain k).comap
      (Connection.pull h).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,hpq,hv⟩
    exact total_mem (h.pullForm_type hv) hpq
  exact H (v.property.2 b).1

theorem expression_val (ha : y ∈ a.base) :
    evaluate a.domain (a.e y) (expression hF v a b e) = values v Q F a y := by
  rw [values_eq hF v a b.val ha (e ha) (b.property (e ha)),through,
    real_read v _ b.property (e ha)]
  refine ((along_substitution hF a b.val e).pullForm_apply _ (a.to_domain ha)).trans ?_
  rw [along_value a b.val F ha]

theorem expression_coord {z : H a.dim} (hz : z ∈ a.domain) :
    evaluate a.domain z (expression hF v a b e) = values v Q F a (a.e.symm z) := by
  simpa only [a.e.right_inv hz.1] using expression_val hF v a b e (a.from_domain hz)

theorem smaller (F : Y ⟶ X) (a : Q.Display) (T : Opens Y) (y : Y) :
    values v Q F (a.cut T) y = values v Q F a y := rfl

end PullForms


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
