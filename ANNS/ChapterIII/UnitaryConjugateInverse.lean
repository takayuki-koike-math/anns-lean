module

public import ANNS.ChapterIII.DualOrthonormalFrames
public import ANNS.ChapterIII.SerreWedgeSymmetry
public import ANNS.ChapterIII.NormalDisplayTest

/-! # ANNS III.2.124. Conjugating twice and the typewise harmonicity criterion -/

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


include g h in
theorem vanishes_locally {z : P.MixedForm ⊤}
    (e : ∀ x, ∃ a : P.Inside ⊤, x ∈ a.val.base ∧ ∀ i, z.val a i = 0) : z = 0 := by
  apply local_zero g h
  intro x _
  obtain ⟨a,ha,he⟩ := e x
  refine ⟨a,⟨a.val.e x,a.val.to_domain ha⟩,a.val.e.left_inv (a.val.source ha),?_⟩
  funext i
  rw [values,he,map_zero]
  rfl

include g w in
theorem conjugate_twice (v : P.Form ⊤ p q) :
    B.flip.metricDual w.metric (B.metricDual u.metric v) = v := by
  apply P.asMixed_injective ⊤ p q
  apply sub_eq_zero.mp
  apply vanishes_locally g u.metric
  intro x
  obtain ⟨c,hc,ha,hb⟩ := B.simultaneous u w x
  let a : P.Inside ⊤ := ⟨c,le_top⟩
  refine ⟨a,hc,fun i ↦ sub_eq_zero.mpr ?_⟩
  let y := B.metricDual u.metric v
  have f : y.val (B.inside a) i = cbar a.val.domain (v.val a i) :=
    B.conjugate_at u.metric v (a := a) ha i
  have k : (B.flip.metricDual w.metric y).val (B.flip.inside (B.inside a)) i =
      cbar a.val.domain (y.val (B.inside a) i) :=
    B.flip.conjugate_at w.metric y (a := B.inside a) hb i
  rw [B.flip_column,f,cbar_twice] at k
  exact k

theorem kernel_iff (v : P.Form ⊤ p q) :
    v ∈ harmonic g h p q ↔ Hodge.box g h ⊤ (P.asMixed ⊤ p q v) = 0 := by
  change laplace g h ⊤ p q v = 0 ↔ _
  rw [← (P.asMixed_injective ⊤ p q).eq_iff, map_zero]
  rfl

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
