module

public import ANNS.ChapterIII.SmoothL2Pairing

/-! # ANNS III.2.105. Compact smooth multiples detect every nonzero value in a bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

theorem multiple_values {f : X → ℂ} (hf : P.SmoothOn ⊤ f) (v : P.MixedForm ⊤)
    (a : P.Inside ⊤) (z : a.val.domain) :
    values (hf.form.wedge v) a z = f (a.val.e.symm z) • values v a z := by
  funext j
  change Bidegree.evaluate a.val.domain z (Bidegree.WithFrame.Connection.scalar a.val.domain (hf.read a) * v.val a j) =
    f (a.val.e.symm z) • Bidegree.evaluate a.val.domain z (v.val a j)
  rw [wedge_eval,scalar_eval,hf.read_eq _ z.property,smul_mul_assoc,one_mul]

theorem point_multiple {f : X → ℂ} (hf : P.SmoothOn ⊤ f) (u v : P.MixedForm ⊤) (y : X) :
    point g h (hf.form.wedge u) v y = f y * point g h u v y := by
  rw [← point_smul]
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have hv : values (hf.form.wedge u) a z = values (f y • u) a z := by
    rw [multiple_values,show a.val.e.symm z = y from a.val.e.left_inv (a.val.source ha)]
    exact funext fun j ↦ (map_smul (Bidegree.evaluate a.val.domain z) (f y) (u.val a j)).symm
  rw [point_chart g h _ _ a ha,point_chart g h _ _ a ha,pointPair,pointPair,hv]

theorem point_multiple' {f : X → ℂ} (hf : P.SmoothOn ⊤ f) (u v : P.MixedForm ⊤) (y : X) :
    point g h u (hf.form.wedge v) y = conj (f y) * point g h u v y := by
  rw [point_symm,point_multiple,map_mul,← point_symm]

theorem choose_weight [SigmaCompactSpace X] [T2Space X] (P : Presentation A V r)
    (b : A.Pure n) (x : X) :
    ∃ f : X → ℝ, P.SmoothOn ⊤ (fun y ↦ (f y : ℂ)) ∧ HasCompactSupport f ∧
      (∀ y,0 ≤ f y) ∧ 0 < f x := by
  let := b.charted
  let := b.real ∞
  obtain ⟨Q,hn⟩ := partition_nonnegative (E := H n)
    (U := fun _ : Unit ↦ (univ : Set X)) (isCompact_singleton (x := x))
    (fun _ ↦ isOpen_univ) (fun _ _ ↦ mem_iUnion.mpr ⟨(),trivial⟩)
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((Q.sum_eq_one x (mem_singleton x)).trans_ne one_ne_zero)
  exact ⟨Q.weight i,smooth_weight P b (Q.weight i).contMDiff,Q.compact i,hn i,
    lt_of_le_of_ne (hn i x) hi.symm⟩

theorem compact_multiple {f : X → ℝ}
    (hf : P.SmoothOn ⊤ (fun y ↦ (f y : ℂ))) (hc : HasCompactSupport f) (v : P.MixedForm ⊤) :
    Compact (hf.form.wedge v) := by
  refine ⟨tsupport f,hc,fun a z hz ↦ ?_⟩
  rw [multiple_values,image_eq_zero_of_notMem_tsupport hz,Complex.ofReal_zero,zero_smul]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
