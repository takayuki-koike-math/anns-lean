module

public import ANNS.ChapterIII.MetricDensityRatio
public import ANNS.ChapterIII.HermitianCompleteness
public import ANNS.ChapterIII.KahlerCondition

/-! # ANNS III.2.111. Adding a positive multiple of a second metric preserves the Kähler condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace Fundamental

open Atlas Atlas.Pure
variable {A : Atlas X} (h : A.Pure n) {c d : OpenPartialHomeomorph X (H n)} {z : H n} {x : X}

variable {h}

open Manifold Bundle Bornology
open scoped Bundle InnerProductSpace

namespace Metric

variable (a : Metric h)
local notation "T" => 𝓘(ℝ,H n)

variable (b : Metric h)
open HodgeVolume Bidegree.FiberHodge
set_option backward.defeqAttrib.useBackward true

/-- Parameterized by ε = t² to stay positive at all real parameters. -/
def perturb (t : ℝ) : Metric h := by
  let f := fun x ↦ a.val x + (t^2) • b.val x
  refine ⟨f,fun x ↦ (a.property.1 x).add_posSemidef
    ((b.property.1 x).posSemidef.smul (sq_nonneg t)),?_⟩
  intro c hc z hz i j
  have he : h.matrixIn f c = h.matrixIn a.val c + (t^2) • h.matrixIn b.val c := by
    funext w
    simp only [matrixIn,f,pull,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Pi.add_apply,Pi.smul_apply]
  rw [he]
  exact (a.property.2 c hc z hz i j).add
    ((b.property.2 c hc z hz i j).const_smul (t^2))

theorem perturb_apply (t : ℝ) (x : X) : (a.perturb b t).val x = a.val x + (t^2) • b.val x := rfl

theorem perturb_chart (t : ℝ) (c : OpenPartialHomeomorph X (H n)) :
    h.matrixIn (a.perturb b t).val c = h.matrixIn a.val c + (t^2) • h.matrixIn b.val c := by
  funext w
  simp only [matrixIn,perturb_apply,pull,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Pi.add_apply,Pi.smul_apply]

theorem perturb_dominates (t : ℝ) : Dominates (a.perturb b t) a := by
  intro x
  rw [perturb_apply,add_sub_cancel_left]
  exact (b.property.1 x).posSemidef.smul (sq_nonneg t)

theorem perturb_mono {s t : ℝ} (hs : 0 ≤ s) (he : s ≤ t) :
    Dominates (a.perturb b t) (a.perturb b s) := by
  intro x
  rw [perturb_apply,perturb_apply,add_sub_add_left_eq_sub,← sub_smul]
  exact (b.property.1 x).posSemidef.smul (sub_nonneg.mpr (pow_le_pow_left₀ hs he 2))

theorem perturb_form (t : ℝ) (c : OpenPartialHomeomorph X (H n)) :
    NormalCoordinates.form (h.matrixIn (a.perturb b t).val c) =
      NormalCoordinates.form (h.matrixIn a.val c) +
      (t^2) • NormalCoordinates.form (h.matrixIn b.val c) := by
  rw [perturb_chart]
  funext z
  simp only [NormalCoordinates.form,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
    mul_add,mul_smul_comm,add_smul,smul_assoc,Finset.sum_add_distrib,Finset.smul_sum]

theorem perturb_kahler (ha : a.Kahler) (hb : b.Kahler) (t : ℝ) : (a.perturb b t).Kahler := by
  intro x
  let c := h.coord x
  have hd (d : Metric h) : DifferentiableAt ℝ
      (NormalCoordinates.form (h.matrixIn d.val c)) (c x) :=
    form_deriv (d.property.2 _ (h.admitted x) _ (c.map_source (h.mem x)))
  apply ((a.perturb b t).at_point_iff x).mpr
  rw [perturb_form,extDeriv_add (hd a) ((hd b).const_smul (t^2)),
    extDeriv_smul,(a.at_point_iff x).mp (ha x),(b.at_point_iff x).mp (hb x),
    smul_zero,zero_add]

end Metric

end Fundamental

end ANNS.ChapterIII.ComplexGeometry
