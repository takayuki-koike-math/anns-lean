module

public import ANNS.ChapterIII.OhsawaDivisor

/-! # ANNS III.2.194. Multiplication by a section on the right factor of a valued bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2910000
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
variable (a : N.data.Display) (d : L.data.Display)

def appendSection (M : HolBundle.Object A r) (N : HolBundle.Object A 1)
    (σ : Global L) (x : X) :
    (M.V x ⊗[ℂ] N.V x) →ₗ[ℂ] (M.V x ⊗[ℂ] (N.V x ⊗[ℂ] L.V x)) :=
  (TensorProduct.assoc ℂ (M.V x) (N.V x) (L.V x)).toLinearMap.comp
    ((TensorProduct.mk ℂ (M.V x ⊗[ℂ] N.V x) (L.V x)).flip (ev L x σ))

theorem append_pure (v : M.V x) (w : N.V x) :
    appendSection M N σ x (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] ev L x σ) := rfl

theorem append_read (ha : x ∈ a.base) (hd : x ∈ d.base) (u : M.V x ⊗[ℂ] N.V x) :
    (combined N L a d).extract x 0 (appendSection M N σ x u) =
      evalFrame L d.frame x σ • a.extract x 0 u := by
  induction u using TensorProduct.inductionOn with
  | tmul v w =>
    rw [append_pure,Display.extract_pure,Display.extract_pure,combined_read N L a d ha hd,
      mul_comm,mul_smul]
    rfl
  | add _ _ h k => rw [map_add,map_add,map_add,h,k,smul_add]

theorem append_good (u : ∀ x, M.V x ⊗[ℂ] N.V x)
    (hu : (Tensor.bundle M.data N.data).data.Good u x) :
    (Tensor.bundle M.data (HolBundle.Line.tensor N L).data).data.Good
      (fun y => appendSection M N σ y (u y)) x := by
  obtain ⟨a,ha⟩ := N.data.displays_cover x
  obtain ⟨d,hd⟩ := L.data.displays_cover x
  obtain ⟨j,hj⟩ := M.data.cover x
  have he := (Display.extract_good M.data a ha hj u).mp hu 0
  apply (Display.extract_good M.data (combined N L a d) ⟨ha,hd⟩ hj _).mpr
  intro i
  rw [Subsingleton.elim i 0]
  apply ((eval_good L d.frame σ (d.valid hd)).smul he).congr
  filter_upwards [a.base.isOpen.eventually_mem ha,d.base.isOpen.eventually_mem hd] with y ha' hd'
  rw [append_read σ a d ha' hd',map_smul]

def tensorStep (M : HolBundle.Object A r) (N : HolBundle.Object A 1) (σ : Global L) :
    (Tensor.bundle M.data N.data).data.HolSections ⊤ →ₗ[ℂ]
      (Tensor.bundle M.data (HolBundle.Line.tensor N L).data).data.HolSections ⊤ where
  toFun u := by
    let f := fun y : X => u.val ⟨y,trivial⟩
    have e := ((Tensor.bundle M.data N.data).data.section_criterion u.val f (fun _ => rfl)).mp
      u.property
    let v := fun y : X => appendSection M N σ y (f y)
    exact ⟨fun y => v y.val,((Tensor.bundle M.data (HolBundle.Line.tensor N L).data).data.section_criterion
      _ v (fun _ => rfl)).mpr (fun y hy => append_good σ f (e y hy))⟩
  map_add' u v := Subtype.ext (funext fun y => map_add (appendSection M N σ y.val)
    (u.val y) (v.val y))
  map_smul' c u := Subtype.ext (funext fun y => map_smul (appendSection M N σ y.val) c (u.val y))

end ANNS.ChapterIII.Ohsawa
