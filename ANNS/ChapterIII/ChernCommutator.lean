module

public import ANNS.ChapterIII.ChernTestOperators

/-! # ANNS III.2.107. The commutator with a scalar and its exact weak transpose -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

namespace ChernPart

variable {g h} {l : ℕ} (T : ChernPart g h p q k l)

variable {f : X → ℂ} (hf : P.SmoothOn ⊤ f)

set_option backward.defeqAttrib.useBackward true

def comm (u : Tests P p q) : Tests P k l :=
  T.D (scalarTest hf p q u) - scalarTest hf k l (T.D u)

theorem comm_values (u : Tests P p q) (a : P.Inside ⊤) (z : a.val.domain) :
    values (T.comm hf u).val a z =
      principal T.side (f ∘ a.val.e.symm) z (values u.val a z) := by
  change coordinatesAt a z (T.D (scalarTest hf p q u) - scalarTest hf k l (T.D u)) = _
  rw [_root_.map_sub (coordinatesAt a z) (T.D (scalarTest hf p q u)) (scalarTest hf k l (T.D u))]
  change values (T.D (scalarTest hf p q u)).val a z -
    values (scalarTest hf k l (T.D u)).val a z = _
  rw [T.calcD,scalarTest_val,multiple_values,add_sub_cancel_left]

theorem comm_supported (u : Tests P p q) (hu : Supported u.val K) :
    Supported (T.comm hf u).val K := by
  intro a z hz
  rw [T.comm_values,hu a z hz]
  simp [principal]

theorem splitD (u : Tests P p q) (v : Tests P k l) :
    ⟪embed g h k l v,embed g h k l (T.D (scalarTest hf p q u))⟫_ℂ =
      ⟪embed g h k l v,embed g h k l (scalarTest hf k l (T.D u))⟫_ℂ +
      ⟪embed g h k l v,embed g h k l (T.comm hf u)⟫_ℂ := by
  rw [comm,_root_.map_sub (embed g h k l) (T.D (scalarTest hf p q u)) (scalarTest hf k l (T.D u)),inner_sub_right]
  abel

theorem move_factor (hc : P.SmoothOn ⊤ (fun x ↦ conj (f x))) (u v : Tests P p q) :
    ⟪embed g h p q (scalarTest hc p q u),embed g h p q v⟫_ℂ =
      ⟪embed g h p q u,embed g h p q (scalarTest hf p q v)⟫_ℂ := by
  rw [embed_inner,embed_inner,l2,l2,scalarTest_val,scalarTest_val]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [point_symm,point_multiple,map_mul,starRingEnd_self_apply,← point_symm,point_multiple]

theorem splitB (hc : P.SmoothOn ⊤ (fun x ↦ conj (f x))) (u : Tests P p q) (v : Tests P k l) :
    ⟪embed g h p q u,embed g h p q (T.B (scalarTest hf k l v))⟫_ℂ =
      ⟪embed g h p q u,embed g h p q (scalarTest hf p q (T.B v))⟫_ℂ -
      ⟪embed g h k l (T.comm hc u),embed g h k l v⟫_ℂ := by
  rw [comm,_root_.map_sub (embed g h k l) (T.D (scalarTest hc p q u)) (scalarTest hc k l (T.D u)),inner_sub_left,T.ibp,move_factor hf hc,move_factor hf hc,← T.ibp,
    sub_sub_cancel]

end ChernPart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
