module

public import ANNS.ChapterIII.DolbeaultPair

/-! # ANNS III.1.10. Smooth functions on an open set as zero-extended representatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

/-- The values outside Ω are fixed at zero only to make equality literal.
No regularity across the frontier is requested. -/
def smoothScalars (Ω : Opens (H n)) : Submodule ℂ (H n → ℂ) where
  carrier := {f | ContDiffOn ℝ ∞ f Ω ∧ ∀ x ∉ Ω, f x = 0}
  zero_mem' := ⟨contDiffOn_const,fun _ _ ↦ rfl⟩
  add_mem' := fun ha hb ↦ ⟨ha.1.add hb.1,fun x hx ↦ by simp [ha.2 x hx,hb.2 x hx]⟩
  smul_mem' := fun c _ ha ↦ ⟨contDiffOn_const.smul ha.1,fun x hx ↦ by simp [ha.2 x hx]⟩

abbrev Scalar (Ω : Opens (H n)) := ↥(smoothScalars Ω)

variable {Ω : Opens (H n)} {x : H n}

def ofSmooth (f : H n → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) : Scalar Ω :=
  ⟨(Ω : Set (H n)).indicator f,
    hf.congr (fun _ h ↦ indicator_of_mem h f),
    fun _ h ↦ indicator_of_notMem h f⟩

theorem ofSmooth_eq (f : H n → ℂ) (hf : ContDiffOn ℝ ∞ f Ω) (hx : x ∈ Ω) :
    (ofSmooth f hf).val =ᶠ[𝓝 x] f := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy f

theorem scalar_ext {f g : Scalar Ω} (h : EqOn f.val g.val (Ω : Set _)) : f = g := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Ω
  · exact h hx
  · exact (f.property.2 x hx).trans (g.property.2 x hx).symm

theorem scalar_smooth (f : Scalar Ω) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ f.val x :=
  f.property.1.contDiffAt (Ω.isOpen.mem_nhds hx)

theorem scalar_diff (f : Scalar Ω) (hx : x ∈ Ω) : DifferentiableAt ℝ f.val x :=
  (scalar_smooth f hx).differentiableAt (by simp)

def dirValue (Ω : Opens (H n)) (u : H n) (f : Scalar Ω) : Scalar Ω :=
  ofSmooth (fun y ↦ fderiv ℝ f.val y u)
    (fun _ hy ↦ (((scalar_smooth f hy).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := u))).contDiffWithinAt)

theorem dirValue_eq (f : Scalar Ω) (u : H n) (hx : x ∈ Ω) :
    (dirValue Ω u f).val x = fderiv ℝ f.val x u :=
  indicator_of_mem hx (fun y ↦ fderiv ℝ f.val y u)

def direction (Ω : Opens (H n)) (u : H n) : Module.End ℂ (Scalar Ω) where
  toFun := dirValue Ω u
  map_add' f g := by
    apply scalar_ext
    intro x hx
    change (dirValue Ω u (f+g)).val x = (dirValue Ω u f).val x + (dirValue Ω u g).val x
    rw [dirValue_eq _ _ hx,dirValue_eq _ _ hx,dirValue_eq _ _ hx]
    change fderiv ℝ (f.val + g.val) x u = _
    rw [fderiv_add (scalar_diff f hx) (scalar_diff g hx),add_apply]
  map_smul' c f := by
    apply scalar_ext
    intro x hx
    change (dirValue Ω u (c • f)).val x = c • (dirValue Ω u f).val x
    rw [dirValue_eq _ _ hx,dirValue_eq _ _ hx]
    change fderiv ℝ (c • f.val) x u = _
    rw [fderiv_const_smul (scalar_diff f hx),smul_apply]

theorem direction_eq (f : Scalar Ω) (u : H n) (hx : x ∈ Ω) :
    (direction Ω u f).val =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f.val y u := by
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy using dirValue_eq f u hy

theorem mixed_scalar (f : Scalar Ω) (u v : H n) (hx : x ∈ Ω) :
    (direction Ω u (direction Ω v f)).val x = fderiv ℝ (fderiv ℝ f.val) x u v := by
  refine ((direction_eq _ u hx).self_of_nhds).trans ?_
  change fderiv ℝ (direction Ω v f).val x u = _
  rw [(direction_eq f v hx).fderiv_eq]
  rw [fderiv_clm_apply (((scalar_smooth f hx).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)) (differentiableAt_const v)]
  simp

theorem direction_comm (Ω : Opens (H n)) (u v : H n) (f : Scalar Ω) :
    direction Ω u (direction Ω v f) = direction Ω v (direction Ω u f) := by
  apply scalar_ext
  intro x hx
  rw [mixed_scalar f u v hx,mixed_scalar f v u hx]
  exact (scalar_smooth f hx).isSymmSndFDerivAt (by simp) u v

end ANNS.ChapterIII.Bidegree
