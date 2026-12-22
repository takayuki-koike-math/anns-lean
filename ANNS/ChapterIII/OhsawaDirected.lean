module

public import ANNS.ChapterIII.OhsawaSectionStep
public import Mathlib.Algebra.Colimit.Module

/-! # ANNS III.2.194. Directed system of holomorphic forms with values in successive tensor powers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2830000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable {L N R : HolBundle.Object A 1} (F : L.data.Frame U) (G : N.data.Frame U)
local notation "I₀" => HolBundle.Line.trivial A
local notation "E" => HolBundle.Line.power L
open ComplexGeometry.Tangent
variable {M : HolBundle.Object A r} (σ : Global L)
variable (b : A.Pure n) (p : ℕ)

def advance (i j : ℕ) (h : i ≤ j) : stage L p i →ₗ[ℂ] stage L p j :=
  Nat.leRecOn (motive:=fun m => stage L p i →ₗ[ℂ] stage L p m) h
    (fun {m} f => (step σ b p m).comp f) LinearMap.id

theorem advance_self (i : ℕ) : advance σ b p i i le_rfl = LinearMap.id :=
  Nat.leRecOn_self _

theorem advance_succ {i j : ℕ} (h : i ≤ j) :
    advance σ b p i (j+1) (Nat.le_succ_of_le h) =
      (step σ b p j).comp (advance σ b p i j h) := Nat.leRecOn_succ h _

theorem advance_one (i : ℕ) :
    advance σ b p i (i+1) (Nat.le_succ i) = step σ b p i := by
  rw [advance_succ σ b p (le_refl i),advance_self,LinearMap.comp_id]

theorem advance_trans {i j k : ℕ} (h : i ≤ j) (l : j ≤ k) :
    advance σ b p i k (h.trans l) = (advance σ b p j k l).comp (advance σ b p i j h) := by
  induction k,l using Nat.le_induction with
  | base => rw [advance_self,LinearMap.id_comp]
  | succ k hk ih =>
    rw [advance_succ σ b p (h.trans hk),advance_succ σ b p hk,ih,LinearMap.comp_assoc]

instance directed : DirectedSystem (stage L p) (fun i j k => ⇑(advance σ b p i j k)) where
  map_self i x := by rw [advance_self]; rfl
  map_map i j k h l x := DFunLike.congr_fun (advance_trans σ b p h l).symm x

theorem divide_advance (e : ∀ x ∈ U, evalFrame L F x σ = 1)
    (i j : ℕ) (h : i ≤ j) (u : stage L p i) :
    divide F j (advance σ b p i j h u) = divide F i u := by
  induction j,h using Nat.le_induction with
  | base => rw [advance_self]; rfl
  | succ j hj ih =>
    rw [advance_succ σ b p hj,LinearMap.comp_apply,divide_step F σ b p e,ih]

end ANNS.ChapterIII.Ohsawa
