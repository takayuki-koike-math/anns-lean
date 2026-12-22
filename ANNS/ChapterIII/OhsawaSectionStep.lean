module

public import ANNS.ChapterIII.OhsawaTensorAction

/-! # ANNS III.2.194. On the nonzero locus, the canonical section implements the transition after division. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3290000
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

theorem append_value (C : Chart X) (a : A.Admits C) (hx : x ∈ C.e.source) (hu : x ∈ U)
    (u : M.V x ⊗[ℂ] N.V x) :
    (inFrame (productFrame G F) C a).val.extract x 0 (appendSection M N σ x u) =
      evalFrame L F x σ • (inFrame G C a).val.extract x 0 u := by
  let d := (inFrame G C a).val
  let e := (inFrame F C a).val
  let c := (inFrame (productFrame G F) C a).val
  have h : c.frame.read x = (combined N L d e).frame.read x := by
    rw [Frame.read,Frame.read,dite_eq_left (show x ∈ c.T from hu),
      dite_eq_left (show x ∈ (combined N L d e).T from ⟨hu,hu⟩)]
    rfl
  have q : c.extract (W:=M.V) x 0 = (combined N L d e).extract (W:=M.V) x 0 := by
    rw [Display.extract,Display.extract,h]
  rw [q]
  exact append_read σ d e ⟨hx,hu⟩ ⟨hx,hu⟩ u

abbrev stage (L : HolBundle.Object A 1) (p j : ℕ) :=
  (HolBundle.Line.power L j).data.Kernel ⊤ p

def step (j : ℕ) : stage L p j →ₗ[ℂ] stage L p (j+1) :=
  (omegaKernel b p (E (j+1)) ⊤).toLinearMap.comp
    ((tensorStep (Tangent.forms b p) (E j) σ).comp
      (omegaKernel b p (E j) ⊤).symm.toLinearMap)

theorem step_read (j : ℕ) (w : stage L p j) (C : Chart X) (a : A.Admits C)
    (hx : x ∈ C.e.source) (hu : x ∈ U) :
    readForm (powerFrame F (j+1)) (onOpen U (step σ b p j w).val) C a x =
      evalFrame L F x σ • readForm (powerFrame F j) (onOpen U w.val) C a x := by
  obtain ⟨u,rfl⟩ := (omegaKernel b p (E j) ⊤).surjective w
  let t := tensorStep (Tangent.forms b p) (E j) σ u
  have m : step σ b p j (omegaKernel b p (E j) ⊤ u) = omegaKernel b p (E (j+1)) ⊤ t :=
    congrArg (fun z => omegaKernel b p (E (j+1)) ⊤
      (tensorStep (Tangent.forms b p) (E j) σ z)) (LinearEquiv.symm_apply_apply _ u)
  let d := (inFrame (powerFrame F j) C a).val
  let e := (inFrame (powerFrame F (j+1)) C a).val
  have hd : x ∈ d.base := ⟨hx,hu⟩
  have he : x ∈ e.base := ⟨hx,hu⟩
  rw [m,readForm,readForm,onOpen,onOpen,Form.point_restrict _ e le_top he hu,
    Form.point_restrict _ d le_top hd hu,omegaKernel_eval _ _ _ _ e he trivial,
    omegaKernel_eval _ _ _ _ d hd trivial]
  have v := append_value (M:=Tangent.forms b p) F (powerFrame F j) σ C a hx hu (u.val ⟨x,trivial⟩)
  exact (congrArg (Tangent.readAt b p C x) v).trans (map_smul _ _ _)

theorem divide_step (e : ∀ x ∈ U, evalFrame L F x σ = 1) (j : ℕ) (w : stage L p j) :
    divide F (j+1) (step σ b p j w) = divide F j w := by
  apply Subtype.ext
  apply read_ext (oneFrame A U)
  intro C a x hx hu
  change readForm _ (convertForm (powerFrame F (j+1)) _ (onOpen U (step σ b p j w).val)) _ _ _ =
    readForm _ (convertForm (powerFrame F j) _ (onOpen U w.val)) _ _ _
  rw [convert_point _ _ _ C a hx hu,convert_point _ _ _ C a hx hu,
    step_read F σ b p j w C a hx hu,e x hu,one_smul]

end ANNS.ChapterIII.Ohsawa

