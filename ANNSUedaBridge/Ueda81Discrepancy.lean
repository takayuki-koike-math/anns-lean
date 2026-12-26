module

public import ANNSUedaBridge.Ueda81Specified

/-! # ANNS IV.8.1. Use the order of subtraction of local lifts in Proposition IV.8.1. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

variable [T2Space X] (h : interior C = ∅) (ho : A.Order (n+1))

/-- For µ = n+1 this is the cocycle ψⱼ−ψᵢ, written in reduced conormal
frames. The reciprocal comparison in (312) has the opposite sign. -/
def transverseCycle (h : interior C = ∅) (ho : A.Order (n+1)) :
    Cycle (Power.conormalPower A n) ((A.ueda h).patches C) where
  total := (conormalCycle h ho).total
  val i j p hi hj := -(conormalCycle h ho).val i j p hi hj
  regular i j := (Power.conormalPower A n).neg_mem ((conormalCycle h ho).regular i j)
  add i j k p hi hj hk := by
    rw [← (conormalCycle h ho).add i j k p hi hj hk,neg_add]

/-- The derived H¹ class with coefficients in the µ-th conormal power. -/
def uedaClass (h : interior C = ∅) (ho : A.Order (n+1)) :
    (Power.conormalPower A n).HOne := (transverseCycle h ho).cohomology

theorem transverse_value (i j : J) (p : C)
    (hi : p ∈ (A.ueda h).patches C i) (hj : p ∈ (A.ueda h).patches C j)
    {f : Stalk p.val} (hf : A.Leading (i := i) (j := j) ⟨p.property,hi,hj⟩ (n+1) f) :
    (transverseCycle h ho).val i j p hi hj ⟨i,hi⟩ = Ideal.Quotient.mk _ f := by
  change -((conormalCycle h ho).val i j p hi hj ⟨i,hi⟩) = _
  rw [conormalCycle_value h ho i j p hi hj hf,neg_neg]

theorem class_sign : uedaClass h ho = -(conormalCycle h ho).cohomology := by
  let c := conormalCycle h ho
  let z : Cycle (Power.conormalPower A n) ((A.ueda h).patches C) := {
    total := c.total
    val := fun _ _ _ _ _ => 0
    regular := fun _ _ => (Power.conormalPower A n).zero_mem _
    add := fun _ _ _ _ _ _ _ => zero_add _ }
  have hz : z.cohomology = 0 := by
    apply z.zero_iff.mpr
    refine ⟨fun _ => 0,?_⟩
    intro i j p hi hj
    exact (sub_zero (0 : Power.Fiber A p)).symm
  have e := (transverseCycle h ho).subtraction z c (fun i j p hi hj =>
    (zero_sub (c.val i j p hi hj)).symm)
  rw [hz,zero_sub] at e
  exact e

theorem class_in_layer :
    Power.comparison A h (ho.mono (Nat.succ_pos _)) n (uedaClass h ho) = -uedaObs h ho := by
  rw [class_sign,map_neg,conormalCycle_class]
  rfl

end System

end
end ANNS.ChapterIV.SmoothCurve
