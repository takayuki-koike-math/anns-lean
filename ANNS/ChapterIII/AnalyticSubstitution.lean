module

public import ANNS.ChapterIII.FieldType
public import ANNS.ChapterIII.HessianForms
public import ANNS.ChapterIII.BiholomorphicDifferential
public import ANNS.ChapterIII.RealDc
public import ANNS.ChapterIII.LeviComposition
public import ANNS.ChapterIII.VanishingProduct

/-! # ANNS III.1, p.373. Smooth coefficients on open sets and holomorphic substitution -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

def evalScalar (U : Opens (H n)) (x : H n) : Scalar U →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (smoothScalars U).subtype

theorem evaluate_ext {v w : Field (Scalar U) n} (h : ∀ x ∈ U, evaluate U x v = evaluate U x w) :
    v = w :=
  sample_ext (fun x : U ↦ evalScalar U x)
    (fun _ _ e ↦ scalar_ext fun y hy ↦ e ⟨y,hy⟩) (fun x ↦ h x x.property)

theorem type_of_evaluate {v : Field (Scalar U) n}
    (h : ∀ x ∈ U, ofType p q (evaluate U x v)) : v ∈ forms (Scalar U) n p q :=
  sample_typed (fun x : U ↦ evalScalar U x)
    (fun _ _ e ↦ scalar_ext fun y hy ↦ e ⟨y,hy⟩) (fun x ↦ h x x.property)

def byScalar (a : Scalar U) : Module.End ℂ (Scalar U) where
  toFun b := ⟨a.val * b.val, a.property.1.mul b.property.1,
    fun x hx ↦ by simp [a.property.2 x hx]⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

theorem byScalar_apply (a b : Scalar U) (x : H n) :
    (byScalar a b).val x = a.val x * b.val x := rfl

theorem partial_byScalar (a b : Scalar U) (s : Side) (i : Fin n) :
    partialOp (direction U) s i (byScalar a b) =
      byScalar (partialOp (direction U) s i a) b + byScalar a (partialOp (direction U) s i b) := by
  apply scalar_ext
  intro y hy
  rw [Submodule.coe_add,Pi.add_apply,byScalar_apply,byScalar_apply]
  cases s with
  | hol =>
    rw [partial_hol _ _ hy,partial_hol _ _ hy,partial_hol _ _ hy]
    exact D_mul (scalar_diff a hy) (scalar_diff b hy) _
  | anti =>
    rw [partial_anti _ _ hy,partial_anti _ _ hy,partial_anti _ _ hy]
    exact Db_mul (scalar_diff a hy) (scalar_diff b hy) _

structure Substitution (F : H n → H m) (U : Opens (H n)) (V : Opens (H m)) : Prop where
  analytic : AnalyticOnNhd ℂ F U
  map : MapsTo F U V

theorem from_chart (h : Biholomorphic F G U V) : Substitution F U V := ⟨h.forward,h.map⟩

namespace Substitution

theorem smooth (h : Substitution F U V) : ContDiffOn ℝ ∞ F U := fun y hy ↦
  ((h.analytic y hy).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

def scalarBack (h : Substitution F U V) (a : Scalar V) : Scalar U :=
  ofSmooth (a.val ∘ F) (a.property.1.comp h.smooth h.map)

theorem scalarBack_eq (h : Substitution F U V) (a : Scalar V) (hx : x ∈ U) :
    (h.scalarBack a).val =ᶠ[𝓝 x] (a.val ∘ F) := ofSmooth_eq _ _ hx

def scalarMap (h : Substitution F U V) : Scalar V →ₗ[ℂ] Scalar U where
  toFun := h.scalarBack
  map_add' a b := by
    apply scalar_ext
    intro y hy
    rw [Submodule.coe_add,Pi.add_apply,(h.scalarBack_eq _ hy).eq_of_nhds,
      (h.scalarBack_eq a hy).eq_of_nhds,(h.scalarBack_eq b hy).eq_of_nhds]
    rfl
  map_smul' c a := by
    apply scalar_ext
    intro y hy
    rw [RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,(h.scalarBack_eq _ hy).eq_of_nhds,
      (h.scalarBack_eq a hy).eq_of_nhds]
    rfl

theorem scalarMap_apply (h : Substitution F U V) (a : Scalar V) (hx : x ∈ U) :
    (h.scalarMap a).val x = a.val (F x) := (h.scalarBack_eq a hx).eq_of_nhds

end Substitution
end ANNS.ChapterIII.Bidegree
