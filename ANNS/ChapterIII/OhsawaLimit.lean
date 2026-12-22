module

public import ANNS.ChapterIII.OhsawaDirected

/-! # ANNS III.2.194. The complex-linear map from the direct limit of holomorphic twisted forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2430000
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

def divideLinear (F : L.data.Frame U) (p j : ℕ) : stage L p j →ₗ[ℂ] ScalarHol A U p where
  toFun := divide F j
  map_add' u v := by
    apply Subtype.ext
    exact map_add ((frames (powerFrame F j) (oneFrame A U) p 0).toLinearMap.comp
      (onOpen U)) u.val v.val
  map_smul' z u := by
    apply Subtype.ext
    exact map_smul ((frames (powerFrame F j) (oneFrame A U) p 0).toLinearMap.comp
      (onOpen U)) z u.val

abbrev Limit := Module.DirectLimit (stage L p) (advance σ b p)

def includeStage (i : ℕ) : stage L p i →ₗ[ℂ] Limit σ b p :=
  Module.DirectLimit.of ℂ ℕ (stage L p) (advance σ b p) i

theorem include_step (i : ℕ) (u : stage L p i) :
    includeStage σ b p (i+1) (step σ b p i u) = includeStage σ b p i u := by
  rw [← advance_one σ b p i]
  exact Module.DirectLimit.of_f

variable (e : ∀ x ∈ U, evalFrame L F x σ = 1)

def fromLimit : Limit σ b p →ₗ[ℂ] ScalarHol A U p :=
  Module.DirectLimit.lift ℂ ℕ (stage L p) (advance σ b p)
    (divideLinear F p) (divide_advance F σ b p e)

theorem fromLimit_compute (i : ℕ) (u : stage L p i) :
    fromLimit F σ b p e (includeStage σ b p i u) = divide F i u :=
  Module.DirectLimit.lift_of _ _ u

theorem limit_mem (v : ScalarHol A U p) :
    v ∈ Set.range (fromLimit F σ b p e) ↔ ∃ j, ∃ u : stage L p j, divide F j u = v := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨i,u,rfl⟩ := Module.DirectLimit.exists_of (G:=stage L p) (f:=advance σ b p) w
    exact ⟨i,u,(fromLimit_compute F σ b p e i u).symm⟩
  rintro ⟨i,u,rfl⟩
  exact ⟨_,fromLimit_compute F σ b p e i u⟩

end ANNS.ChapterIII.Ohsawa
