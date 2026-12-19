module

public import ANNS.ChapterIII.CompactDolbeaultHodge
public import ANNS.ChapterIII.UnitaryConjugateInverse
public import ANNS.ChapterIII.HodgeKernelEnergy
public import ANNS.ChapterIII.PureClosedForm

/-! # ANNS III.2.125. The smooth Dolbeault decomposition with explicit bidegrees and zero edge terms -/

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

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)

variable [T2Space X] [CompactSpace X]


theorem mixed_split {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val) :
    ∃ z a d : P.MixedForm ⊤,
      box g h ⊤ z = 0 ∧ P.ofDegree p q z.val ∧
      P.ofDegree p (q-1) a.val ∧ (q = 0 → a = 0) ∧
      P.ofDegree p (q+1) d.val ∧ v = z + anti P ⊤ a + antiDag g h ⊤ d := by
  let v' : P.Form ⊤ p q := ⟨v.val,v.property,hv⟩
  obtain ⟨z,a,d,he⟩ := decompose g h p q v'
  let b : P.Form ⊤ p (q-1) := if q = 0 then 0 else a
  have hb : P.asMixed ⊤ p q (previous P p q a) = anti P ⊤ (P.asMixed ⊤ p (q-1) b) := by
    dsimp only [b]
    cases q with
    | zero => simp only [previous,LinearMap.zero_apply,ite_true,map_zero]
    | succ q => rw [ite_eq_right (Nat.succ_ne_zero q)]; rfl
  refine ⟨P.asMixed ⊤ p q z.val,P.asMixed ⊤ p (q-1) b,P.asMixed ⊤ p (q+1) d,
    (Partners.kernel_iff g h _).mp z.property,z.val.property.2,b.property.2,?_,d.property.2,?_⟩
  · intro hq
    dsimp only [b]
    rw [ite_eq_left hq,map_zero]
  · have e := congrArg (P.asMixed ⊤ p q) he
    rw [map_add,map_add,hb,dagger_mixed] at e
    exact e

omit [T2Space X] [CompactSpace X] in
theorem anti_twice (v : P.MixedForm U) : anti P U (anti P U v) = 0 :=
  DFunLike.congr_fun (anti_square P U) v

omit [T2Space X] [CompactSpace X] in
theorem hol_twice (v : P.MixedForm U) : hol h U (hol h U v) = 0 :=
  DFunLike.congr_fun (hol_square h U) v

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
