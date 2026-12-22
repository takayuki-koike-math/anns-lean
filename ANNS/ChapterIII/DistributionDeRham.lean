module

public import ANNS.ChapterIII.ScalarDistributionChange

/-! # ANNS III.2.139–140. Global currents, coboundaries and de Rham classes -/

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

abbrev Columns := ∀ a : P.Display,LocalCurrent a.domain

def space (k : ℕ) : Submodule ℂ (Columns P) where
  carrier := {S | (∀ a b : P.Display,∀ e : a.base ≤ b.base,
    a.pullDistribution b e (S b) = S a) ∧ ∀ a,S a ∈ total a.domain k}
  zero_mem' := ⟨fun _ _ _ => map_zero _,fun _ => Submodule.zero_mem _⟩
  add_mem' {v w} hv hw := by
    refine ⟨fun a b e => ?_,fun a => Submodule.add_mem _ (hv.2 a) (hw.2 a)⟩
    rw [Pi.add_apply,map_add,hv.1 a b e,hw.1 a b e]
    rfl
  smul_mem' c v hv := by
    refine ⟨fun a b e => ?_,fun a => Submodule.smul_mem _ c (hv.2 a)⟩
    rw [Pi.smul_apply,map_smul,hv.1 a b e]
    rfl

abbrev Forms (k : ℕ) := ↥(space P k)

def differential (k : ℕ) : Forms P k →ₗ[ℂ] Forms P (k+1) where
  toFun S := ⟨fun a => d (currentDirection a.domain) (S.val a),by
    refine ⟨fun a b e => ?_,fun a => diff (S.property.2 a)⟩
    rw [pull_d,S.property.1 a b e]⟩
  map_add' S T := Subtype.ext (funext fun a =>
    map_add (d (currentDirection a.domain)) (S.val a) (T.val a))
  map_smul' c S := Subtype.ext (funext fun a =>
    map_smul (d (currentDirection a.domain)) c (S.val a))

theorem square (S : Forms P k) :
    differential P (k+1) (differential P k S) = 0 :=
  Subtype.ext (funext fun a => diff_square (S.val a))

def Closed (k : ℕ) := LinearMap.ker (differential P k)

instance closedGroup (k : ℕ) : AddCommGroup (Closed P k) := (Closed P k).addCommGroup

instance closedModule (k : ℕ) : Module ℂ (Closed P k) := (Closed P k).module

def boundary (k : ℕ) : Forms P k →ₗ[ℂ] Closed P (k+1) :=
  (differential P k).codRestrict _ (fun v => LinearMap.mem_ker.mpr (square P v))

def exactSpace : (k : ℕ) → Submodule ℂ (Closed P k)
  | 0 => ⊥
  | k+1 => (boundary P k).range

def Cohomology (k : ℕ) := Closed P k ⧸ exactSpace P k

instance cohomGroup (k : ℕ) : AddCommGroup (Cohomology P k) :=
  Submodule.Quotient.addCommGroup (exactSpace P k)

instance cohomModule (k : ℕ) : Module ℂ (Cohomology P k) :=
  Submodule.Quotient.module (exactSpace P k)

def ofClosed (k : ℕ) : Closed P k →ₗ[ℂ] Cohomology P k := (exactSpace P k).mkQ

theorem ofClosed_eq (S T : Closed P (k+1)) :
    ofClosed P (k+1) S = ofClosed P (k+1) T ↔ ∃ w : Forms P k,boundary P k w = S-T :=
  Submodule.Quotient.eq (exactSpace P (k+1))

theorem exact_add (S : Closed P (k+1)) (v : Forms P k) :
    ofClosed P (k+1) (S + boundary P k v) = ofClosed P (k+1) S :=
  (ofClosed_eq P _ _).mpr ⟨v,(add_sub_cancel_left _ _).symm⟩

end ANNS.ChapterIII.ComplexGeometry.CurrentDR