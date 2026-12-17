module

public import ANNS.ChapterIII.ClosedScalars
public import ANNS.ChapterIII.RealAtOverlap

/-! # ANNS III.2.22. Reading a zero-form without choosing a preferred chart -/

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

open Bidegree.WithFrame.Connection

variable {P} (v : P.RealForms U 0)

theorem realAt_scalar (a : P.Display) :
    ∃ t : ℝ, realAt v a x = unitForm a.dim (t : ℂ) := by
  let b : P.Inside U := ⟨a.cut U,a.cut_in U⟩
  obtain ⟨f,hf⟩ := total_zero (v.property.2 b).1
  have h := (v.property.2 b).2
  rw [← hf,cbar_scalar] at h
  have e : star (f.val (a.e x)) = f.val (a.e x) :=
    congrArg (fun g : Scalar b.val.domain ↦ g.val (a.e x)) (scalar_inj h)
  rw [Complex.star_def] at e
  refine ⟨(f.val (a.e x)).re,?_⟩
  change evaluate b.val.domain (a.e x) (v.val b) = _
  rw [← hf,scalar_eval,Complex.conj_eq_iff_re.mp e]
  rfl

def realValue (x : X) : ℝ :=
  let a := (P.displays_cover x).choose
  (constantPart a.dim (realAt v a x)).re

theorem realAt_read_zero (a : P.Display) (hx : x ∈ a.base) (hu : x ∈ U) :
    realAt v a x = unitForm a.dim (realValue v x : ℂ) := by
  let b := (P.displays_cover x).choose
  have hb : x ∈ b.base := (P.displays_cover x).choose_spec
  obtain ⟨t,ht⟩ := realAt_scalar v b
  have e := realAt_coords v (a.cut b.base) b (a.cut_in b.base) (x := x) ⟨hx,hb⟩ hu
  have h : realAt v (a.cut b.base) x = realAt v a x := by
    rw [realAt_coords v _ a (a.cut_le b.base) ⟨hx,hb⟩ hu]
    change Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) (realAt v a x) = _
    rw [a.coords_self hx,back_one]
  rw [ht,unitForm_apply,map_smul,map_one] at e
  rw [show realValue v x = t by
    change (constantPart b.dim (realAt v b x)).re = t
    rw [ht,constant_unit,Complex.ofReal_re]]
  exact h.symm.trans e

theorem realValue_read (a : P.Inside U) {f : Scalar a.val.domain}
    (hf : scalar _ f = v.val a) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    (realValue v (a.val.e.symm z) : ℂ) = f.val z := by
  have ha := a.val.from_domain hz
  have h := realAt_read_zero v a.val ha (a.property ha)
  rw [real_read v a.val a.property ha,← hf,a.val.e.right_inv hz.1,scalar_eval] at h
  exact (Function.LeftInverse.injective (constant_unit a.val.dim)) h.symm

theorem realValue_smooth : P.SmoothReal U (realValue v) := by
  intro a
  obtain ⟨f,hf⟩ := total_zero (v.property.2 a).1
  apply (Complex.reCLM.contDiff.comp_contDiffOn f.property.1).congr
  intro z hz
  change realValue v (a.val.e.symm z) = (f.val z).re
  rw [← realValue_read v a hf hz,Complex.ofReal_re]

theorem realValue_zeroForm : (realValue_smooth v).zeroForm = v := by
  apply Subtype.ext
  funext a
  obtain ⟨f,hf⟩ := total_zero (v.property.2 a).1
  change scalar _ ((realValue_smooth v).complex.read a) = _
  rw [← hf]
  apply congrArg
  apply scalar_ext
  intro z hz
  rw [(realValue_smooth v).complex.read_eq a hz,realValue_read v a hf hz]

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
