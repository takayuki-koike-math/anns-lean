module

public import ANNS.ChapterIII.DistributionClass

/-! # ANNS III.2.146. Compact support tested on all disjoint bundle charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

variable (P : Presentation A V r)


/-- Use every display, including restrictions, to test the vanishing off a compact set. -/
def supported {G : Type} [AddCommGroup G] {W : P.Display → Type}
    [∀ a, AddCommGroup (W a)] (read : ∀ a, G →+ W a) : AddSubgroup G where
  carrier := {v | ∃ K : Set X, IsCompact K ∧ ∀ a : P.Display,
    Disjoint (a.base : Set X) K → read a v = 0}
  zero_mem' := ⟨∅,isCompact_empty,fun a _ => map_zero (read a)⟩
  add_mem' {v w} hv hw := by
    obtain ⟨K,hK,hv⟩ := hv
    obtain ⟨J,hJ,hw⟩ := hw
    refine ⟨K ∪ J,hK.union hJ,fun a ha => ?_⟩
    rw [map_add,hv a (ha.mono_right subset_union_left),hw a (ha.mono_right subset_union_right),
      add_zero]
  neg_mem' {v} hv := by
    obtain ⟨K,hK,hv⟩ := hv
    exact ⟨K,hK,fun a ha => by rw [map_neg,hv a ha,neg_zero]⟩

def smooth (k : ℕ) : AddSubgroup (P.RealForms ⊤ k) :=
  supported P (W := fun a => Local a.domain) fun a =>
    { toFun := fun v => v.val ⟨a,le_top⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

def dist (k : ℕ) : AddSubgroup (Forms P k) :=
  supported P (W := fun a => LocalCurrent a.domain) fun a =>
    { toFun := fun v => v.val a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

def smoothClosed (k : ℕ) : AddSubgroup (P.ClosedReal ⊤ k) :=
  (smooth P k).comap (P.ClosedReal ⊤ k).subtype.toAddMonoidHom

def distClosed (k : ℕ) : AddSubgroup (Closed P k) :=
  (dist P k).comap (Closed P k).subtype.toAddMonoidHom

theorem smooth_d {v : P.RealForms ⊤ k} (hv : v ∈ smooth P k) :
    P.closedD ⊤ k v ∈ smoothClosed P (k+1) := by
  obtain ⟨K,hk,hs⟩ := hv
  refine ⟨K,hk,fun a ha => ?_⟩
  exact (congrArg (d (direction a.domain)) (hs a ha)).trans (map_zero _)

theorem dist_d {v : Forms P k} (hv : v ∈ dist P k) :
    boundary P k v ∈ distClosed P (k+1) := by
  obtain ⟨K,hk,hs⟩ := hv
  refine ⟨K,hk,fun a ha => ?_⟩
  exact (congrArg (d (currentDirection a.domain)) (hs a ha)).trans (map_zero _)

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact