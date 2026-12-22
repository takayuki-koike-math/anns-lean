module

public import ANNS.ChapterIII.DistributionDeRham

/-! # ANNS III.2.139–140. The smooth-to-current map from the existing real de Rham quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR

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

def includeSmooth (k : ℕ) : P.RealForms ⊤ k →+ Forms P k where
  toFun v := ⟨fun a => asCurrent a.domain (v.val ⟨a,le_top⟩),by
    refine ⟨fun a b e => ?_,fun a => smooth (v.property.2 ⟨a,le_top⟩).1⟩
    rw [a.asCurrent_pull b e]
    exact congrArg (asCurrent a.domain) (v.property.1 a b le_top le_top e).symm⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' v w := Subtype.ext (funext fun a =>
    map_add (asCurrent a.domain) (v.val ⟨a,le_top⟩) (w.val ⟨a,le_top⟩))

theorem includeSmooth_d (v : P.RealForms ⊤ k) :
    differential P k (includeSmooth P k v) = includeSmooth P (k+1) (P.realD ⊤ k v) :=
  Subtype.ext (funext fun a => Potentials.asCurrent_d (v.val ⟨a,le_top⟩))

def includeClosed (k : ℕ) : P.ClosedReal ⊤ k →+ Closed P k where
  toFun v := ⟨includeSmooth P k v.val,by
    apply LinearMap.mem_ker.mpr
    rw [includeSmooth_d,LinearMap.mem_ker.mp v.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' v w := Subtype.ext (map_add _ _ _)

theorem include_boundary (v : P.RealForms ⊤ k) :
    boundary P k (includeSmooth P k v) = includeClosed P (k+1) (P.closedD ⊤ k v) :=
  Subtype.ext (includeSmooth_d P v)

theorem class_congr (v w : P.ClosedReal ⊤ (k+1))
    (he : P.drClass ⊤ (k+1) v = P.drClass ⊤ (k+1) w) :
    ofClosed P (k+1) (includeClosed P (k+1) v) = ofClosed P (k+1) (includeClosed P (k+1) w) := by
  obtain ⟨u,hu⟩ := (P.dr_equal_iff v w).mp he
  apply (ofClosed_eq P _ _).mpr
  exact ⟨includeSmooth P k u,by rw [include_boundary,hu,map_sub]⟩

def compare (k : ℕ) (v : P.DR ⊤ (k+1)) : Cohomology P (k+1) :=
  ofClosed P (k+1) (includeClosed P (k+1) ((P.dr_surj ⊤ (k+1)) v).choose)

theorem compare_class (v : P.ClosedReal ⊤ (k+1)) :
    compare P k (P.drClass ⊤ (k+1) v) = ofClosed P (k+1) (includeClosed P (k+1) v) :=
  class_congr P _ v ((P.dr_surj ⊤ (k+1)) _).choose_spec

def comparison (k : ℕ) : P.DR ⊤ (k+1) →+ Cohomology P (k+1) where
  toFun := compare P k
  map_zero' := by
    rw [← map_zero (P.drClass ⊤ (k+1)),compare_class,map_zero,map_zero]
  map_add' v w := by
    obtain ⟨a,rfl⟩ := P.dr_surj ⊤ (k+1) v
    obtain ⟨b,rfl⟩ := P.dr_surj ⊤ (k+1) w
    rw [← map_add,compare_class,compare_class,compare_class,map_add,map_add]

end ANNS.ChapterIII.ComplexGeometry.CurrentDR