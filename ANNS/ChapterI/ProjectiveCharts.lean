module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousOn

/-! # Affine charts of complex projective space

These are charts for mathlib's actual quotient of nonzero vectors by
nonzero scalar multiples. They are the local coordinates used in the
cell attachment of ANNS I.7.16 / Hatcher, Example 0.6.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped LinearAlgebra.Projectivization

namespace ANNS.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The open chart where the homogeneous linear coordinate does not vanish. -/
def chartDomain (l : E →L[ℂ] ℂ) : Set (ℙ ℂ E) := {p | l p.rep ≠ 0}

@[simp] theorem mem_chartDomain_mk (l : E →L[ℂ] ℂ) (v : E) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ chartDomain l ↔ l v ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change l (Projectivization.mk ℂ v hv).rep ≠ 0 ↔ l v ≠ 0
  rw [← hc]
  simp [Units.smul_def, map_smul, c.ne_zero]

theorem isOpen_chartDomain (l : E →L[ℂ] ℂ) : IsOpen (chartDomain l) := by
  apply Projectivization.isQuotientMap_mk'.isOpen_preimage.mp
  have he : (Projectivization.mk' ℂ : {v : E // v ≠ 0} → ℙ ℂ E) ⁻¹' chartDomain l =
      {v | l v.val ≠ 0} := by
    ext v
    exact mem_chartDomain_mk l v.val v.property
  rw [he]
  exact isOpen_ne.preimage (l.continuous.comp continuous_subtypeVal)

/-- A scale-invariant normalized representative; it is zero outside the chart. -/
def normalized (l : E →L[ℂ] ℂ) : ℙ ℂ E → E :=
  Projectivization.lift (fun v : {v : E // v ≠ 0} ↦ (l v.val)⁻¹ • v.val) (by
    intro a b t he
    have ht : t ≠ 0 := by
      intro ht
      apply a.property
      simpa only [ht, zero_smul] using he
    dsimp
    rw [he, map_smul, smul_eq_mul, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ ht, mul_one])

@[simp] theorem normalized_mk (l : E →L[ℂ] ℂ) (v : E) (hv : v ≠ 0) :
    normalized l (Projectivization.mk ℂ v hv) = (l v)⁻¹ • v := rfl

theorem normalized_coordinate (l : E →L[ℂ] ℂ) (p : ℙ ℂ E) (hp : p ∈ chartDomain l) :
    l (normalized l p) = 1 := by
  induction p using Projectivization.ind with | h v hv =>
  have hl := (mem_chartDomain_mk l v hv).mp hp
  simp [normalized_mk, map_smul, hl]

theorem normalized_ne_zero (l : E →L[ℂ] ℂ) (p : ℙ ℂ E) (hp : p ∈ chartDomain l) :
    normalized l p ≠ 0 := by
  intro he
  have h := normalized_coordinate l p hp
  rw [he, map_zero] at h
  exact zero_ne_one h

theorem mk_normalized (l : E →L[ℂ] ℂ) (p : ℙ ℂ E) (hp : p ∈ chartDomain l) :
    Projectivization.mk ℂ (normalized l p) (normalized_ne_zero l p hp) = p := by
  induction p using Projectivization.ind with | h v hv =>
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(l v)⁻¹, rfl⟩

theorem continuousOn_normalized (l : E →L[ℂ] ℂ) :
    ContinuousOn (normalized l) (chartDomain l) := by
  apply (Projectivization.isQuotientMap_mk'.continuousOn_isOpen_iff (isOpen_chartDomain l)).mpr
  intro v hv
  have hl : l v.val ≠ 0 := (mem_chartDomain_mk l v.val v.property).mp hv
  change ContinuousWithinAt (fun w : {v : E // v ≠ 0} ↦ (l w.val)⁻¹ • w.val) _ v
  exact (((l.continuous.comp continuous_subtypeVal).continuousAt.inv₀ hl).smul
    continuous_subtypeVal.continuousAt).continuousWithinAt

/-- The affine hyperplane l=1, with its subspace topology. -/
def affineSlice (l : E →L[ℂ] ℂ) : Set E := {v | l v = 1}

theorem affineSlice_ne_zero (l : E →L[ℂ] ℂ) (v : affineSlice l) : v.val ≠ 0 := by
  intro he
  have h := v.property
  change l v.val = 1 at h
  rw [he, map_zero] at h
  exact zero_ne_one h

/-- Normalization is a homeomorphism from the actual open projective chart to l=1. -/
def affineChart (l : E →L[ℂ] ℂ) : chartDomain l ≃ₜ affineSlice l where
  toFun p := ⟨normalized l p.val, normalized_coordinate l p.val p.property⟩
  invFun v := ⟨Projectivization.mk ℂ v.val (affineSlice_ne_zero l v),
    (mem_chartDomain_mk l v.val _).mpr (by rw [show l v.val = 1 from v.property]; exact one_ne_zero)⟩
  left_inv p := Subtype.ext (mk_normalized l p.val p.property)
  right_inv v := by
    apply Subtype.ext
    change (l v.val)⁻¹ • v.val = v.val
    rw [show l v.val = 1 from v.property, inv_one, one_smul]
  continuous_toFun := (continuousOn_normalized l).domRestrict.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Projectivization.continuous_mk continuous_subtypeVal (affineSlice_ne_zero l)

end ANNS.Projective
