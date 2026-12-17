module

public import ANNS.ChapterIII.SmoothExteriorWeights
public import ANNS.ChapterIII.TopInvariance

/-! # ANNS III.1, p.373. Pullback of smooth forms, with its bidegree and real structures -/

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

def scalarTable (U : Opens (H n)) : Table (↥U) (Scalar U) where
  eval x := evalScalar U x
  sep _ _ h := scalar_ext fun y hy ↦ h ⟨y,hy⟩

theorem evaluate_bar (x : H n) (v : Field (Scalar U) n) :
    evaluate U x (barField (barScalar U) v) = barAlg n (evaluate U x v) := by
  induction v using TensorProduct.inductionOn with
  | tmul f v =>
    rw [barField_basic,evaluate_basic,evaluate_basic,barAlg_smul]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

namespace Substitution

theorem smooth_exists (h : Substitution F U V) :
    ∃ P : Field (Scalar V) m →ₗ[ℂ] Field (Scalar U) n, ∀ v, ∀ y ∈ U,
      evaluate U y (P v) = back (hol F y) (evaluate V (F y) v) := by
  have hs (g : H n → ℂ) (hg : ContDiffOn ℝ ∞ g U) (a : Scalar V) :
      ∃ b : Scalar U, ∀ y : U, (scalarTable U).eval y b =
        g y * (scalarTable V).eval ⟨F y,h.map y.property⟩ a := by
    refine ⟨byScalar (ofSmooth g hg) (h.scalarMap a),fun y ↦ ?_⟩
    change (ofSmooth g hg).val y * (h.scalarMap a).val y = g y * a.val (F y)
    rw [h.scalarMap_apply _ y.property,(ofSmooth_eq _ _ y.property).eq_of_nhds]
  obtain ⟨P,hP⟩ := h.substitute _ _ hs
  exact ⟨P,fun v y hy ↦ hP v ⟨y,hy⟩⟩

def pullForm (h : Substitution F U V) : Field (Scalar V) m →ₗ[ℂ] Field (Scalar U) n :=
  h.smooth_exists.choose

theorem pullForm_apply (h : Substitution F U V) (v : Field (Scalar V) m) (hx : x ∈ U) :
    evaluate U x (h.pullForm v) = back (hol F x) (evaluate V (F x) v) :=
  h.smooth_exists.choose_spec v x hx

theorem pullForm_type (h : Substitution F U V) {v : Field (Scalar V) m}
    (hv : v ∈ forms (Scalar V) m p q) : h.pullForm v ∈ forms (Scalar U) n p q :=
  type_of_evaluate fun y hy ↦ by
    rw [h.pullForm_apply _ hy]
    exact back_type _ (sample_type (evalScalar V (F y)) hv)

theorem pullForm_bar (h : Substitution F U V) (v : Field (Scalar V) m) :
    h.pullForm (barField (barScalar V) v) = barField (barScalar U) (h.pullForm v) := by
  apply evaluate_ext
  intro y hy
  rw [h.pullForm_apply _ hy,evaluate_bar,evaluate_bar,h.pullForm_apply _ hy,back_bar]

theorem pullForm_scalar (h : Substitution F U V) (f : Scalar V) :
    h.pullForm (f ⊗ₜ[ℂ] 1) = h.scalarMap f ⊗ₜ[ℂ] 1 := by
  apply evaluate_ext
  intro y hy
  rw [h.pullForm_apply _ hy,evaluate_basic,evaluate_basic,h.scalarMap_apply _ hy,map_smul,map_one]

theorem pullForm_trans {k : ℕ} {W : Opens (H k)} {P : H m → H k}
    (h : Substitution F U V) (g : Substitution P V W) (a : Substitution (P ∘ F) U W)
    (v : Field (Scalar W) k) : h.pullForm (g.pullForm v) = a.pullForm v := by
  apply evaluate_ext
  intro y hy
  rw [h.pullForm_apply _ hy,g.pullForm_apply _ (h.map hy),back_mul,a.pullForm_apply _ hy,
    hol_comp (g.analytic _ (h.map hy)).differentiableAt (h.analytic _ hy).differentiableAt]
  rfl

end Substitution

theorem pullForm_cancel (h : Biholomorphic F G U V) (v : Field (Scalar U) n) :
    (from_chart h).pullForm ((from_chart h.symm).pullForm v) = v := by
  apply evaluate_ext
  intro y hy
  rw [Substitution.pullForm_apply _ _ hy,Substitution.pullForm_apply _ _ (h.map hy),
    back_mul,h.jacobian_product hy,back_one,h.left hy]

theorem pullForm_iff (h : Biholomorphic F G U V) (v : Field (Scalar V) m) (p q : ℕ) :
    (from_chart h).pullForm v ∈ forms (Scalar U) n p q ↔ v ∈ forms (Scalar V) m p q := by
  refine ⟨fun hv ↦ ?_,(from_chart h).pullForm_type⟩
  exact (pullForm_cancel h.symm v) ▸ (from_chart h.symm).pullForm_type hv

end ANNS.ChapterIII.Bidegree
