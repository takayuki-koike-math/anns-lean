module

public import ANNS.ChapterIII.ConnectionFrameChange

/-! # ANNS III.2.19. The global endomorphism-valued two-form in (146). -/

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

/-- An End(E)-valued form, in local holomorphic frames on arbitrary charts.
The change of coordinates acts on forms and the change of frame by conjugation. -/
structure EndForm (U : Opens X) (k : ℕ) where
  val : ∀ a : P.Inside U, Square a.val.domain r
  degree : ∀ a i j, val a i j ∈ totalDegree a.val.domain k
  change : ∀ (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U) (h : a.base ≤ b.base),
    val ⟨a,ha⟩ * a.transitionForm b h =
      a.transitionForm b h * pullM (a.substitution b h) r (val ⟨b,hb⟩)

namespace EndForm

variable {P} (Φ : P.EndForm U k)

def restrict (h : T ≤ U) : P.EndForm T k where
  val a := Φ.val ⟨a.val,a.property.trans h⟩
  degree a := Φ.degree ⟨a.val,a.property.trans h⟩
  change a b ha hb l := Φ.change a b (ha.trans h) (hb.trans h) l

def wedge : Module.End ℂ (P.MixedForm U) where
  toFun v := ⟨fun a ↦ Φ.val a *ᵥ v.val a,by
    intro a b ha hb h
    change Φ.val ⟨a,ha⟩ *ᵥ v.val ⟨a,ha⟩ =
      a.transform b h (Φ.val ⟨b,hb⟩ *ᵥ v.val ⟨b,hb⟩)
    rw [P.mixed_change v a b ha hb h,a.transition_eq b h,a.transition_eq b h,
      pull_mulVec,Matrix.mulVec_mulVec,Φ.change a b ha hb h,Matrix.mulVec_mulVec]⟩
  map_add' v w := Subtype.ext
    (funext fun a ↦ (action (Φ.val a)).map_add (v.val a) (w.val a))
  map_smul' c v := Subtype.ext (funext fun a ↦ (action (Φ.val a)).map_smul c (v.val a))

theorem wedge_degree (v : P.MixedForm U)
    (hv : ∀ a i, v.val a i ∈ totalDegree a.val.domain p) (a : P.Inside U) (i : Fin r) :
    (Φ.wedge v).val a i ∈ totalDegree a.val.domain (k+p) := by
  change (∑ j, Φ.val a i j * v.val a j) ∈ _
  exact Submodule.sum_mem _ fun j _ ↦ total_wedge (Φ.degree a i j) (hv a j)

end EndForm

namespace Connection

variable {P} (B : P.Connection)

def tensor (U : Opens X) : P.EndForm U 2 where
  val a := curvature (B.localOp a.val).matrix
  degree a := B.curvature_degree a.val
  change a b _ _ h := B.gauge_curvature a b h

theorem tensor_restrict (h : T ≤ U) : (B.tensor U).restrict h = B.tensor T := rfl

theorem square (U : Opens X) :
    (B.D U).comp (B.D U) = (B.tensor U).wedge :=
  LinearMap.ext fun v ↦ Subtype.ext (funext fun a ↦ B.formula_146 v a)

end Connection

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
