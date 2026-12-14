module

public import ANNS.ChapterI.ProjectiveCell

/-! # Continuous embeddings and the projective hyperplane in I.7.16 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped LinearAlgebra.Projectivization

namespace ANNS.Projective

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A continuous linear change of coordinates induces a projective homeomorphism. -/
def congr (e : E ≃L[ℂ] F) : (ℙ ℂ E) ≃ₜ (ℙ ℂ F) where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    change Projectivization.mk ℂ (e.symm (e v)) _ = Projectivization.mk ℂ v hv
    exact congrArg (Projectivization.mk' ℂ) (Subtype.ext (e.symm_apply_apply v))
  right_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    change Projectivization.mk ℂ (e (e.symm v)) _ = Projectivization.mk ℂ v hv
    exact congrArg (Projectivization.mk' ℂ) (Subtype.ext (e.apply_symm_apply v))
  continuous_toFun := Projectivization.continuous_map e.injective e.continuous
  continuous_invFun := Projectivization.continuous_map e.symm.injective e.symm.continuous

/-- Finite-dimensional linear inclusions give closed projective embeddings. -/
theorem map_isClosedEmbedding [FiniteDimensional ℂ E] (f : E →L[ℂ] F) (hf : Injective f) :
    IsClosedEmbedding (Projectivization.map f.toLinearMap hf) :=
  (Projectivization.continuous_map hf f.continuous).isClosedEmbedding
    (Projectivization.map_injective f.toLinearMap hf)

/-- The copy of projective E at last homogeneous coordinate zero. -/
def hyperplaneInclusion : ℙ ℂ E → ℙ ℂ (E × ℂ) :=
  Projectivization.map (ContinuousLinearMap.inl ℂ E ℂ).toLinearMap
    (fun _ _ h ↦ congrArg Prod.fst h)

theorem continuous_hyperplaneInclusion : Continuous (hyperplaneInclusion (E := E)) :=
  Projectivization.continuous_map _ (ContinuousLinearMap.inl ℂ E ℂ).continuous

theorem hyperplaneInclusion_injective : Injective (hyperplaneInclusion (E := E)) :=
  Projectivization.map_injective _ _

theorem hyperplaneInclusion_isClosedEmbedding [FiniteDimensional ℂ E] :
    IsClosedEmbedding (hyperplaneInclusion (E := E)) :=
  map_isClosedEmbedding (ContinuousLinearMap.inl ℂ E ℂ) _

/-- The complement of the affine chart is exactly the preceding projective space. -/
theorem range_hyperplaneInclusion :
    range (hyperplaneInclusion (E := E)) = (chartDomain (ContinuousLinearMap.snd ℂ E ℂ))ᶜ := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Projectivization.ind with | h v hv =>
    change Projectivization.mk ℂ (v,0) _ ∉ chartDomain _
    rw [mem_chartDomain_mk]
    simp
  · intro hp
    have hp2 : p.rep.2 = 0 := not_not.mp hp
    have hp1 : p.rep.1 ≠ 0 := fun he ↦ p.rep_ne_zero (Prod.ext he hp2)
    refine ⟨Projectivization.mk ℂ p.rep.1 hp1, ?_⟩
    change Projectivization.mk ℂ (p.rep.1,0) _ = p
    have hv : (p.rep.1, (0 : ℂ)) = p.rep := Prod.ext rfl hp2.symm
    convert p.mk_rep using 1
    exact congrArg (fun v : {v : E × ℂ // v ≠ 0} ↦ Projectivization.mk' ℂ v) (Subtype.ext hv)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- On the boundary sphere the characteristic map is precisely the old projective quotient. -/
theorem characteristic_boundary (z : sphere (0 : E) 1) :
    characteristic z.val = hyperplaneInclusion (sphereProjection z) := by
  have hz : ‖z.val‖ = 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using z.property
  change Projectivization.mk ℂ (diskVector z.val) _ = Projectivization.mk ℂ (z.val,0) _
  have he : diskVector z.val = (z.val,0) := by simp [diskVector, hz]
  exact congrArg (fun v : {v : E × ℂ // v ≠ 0} ↦ Projectivization.mk' ℂ v) (Subtype.ext he)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The attaching sphere maps onto the entire preceding projective hyperplane. -/
theorem image_characteristic_sphere :
    characteristic '' sphere (0 : E) 1 = range (hyperplaneInclusion (E := E)) := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨sphereProjection ⟨z,hz⟩, (characteristic_boundary ⟨z,hz⟩).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨z,rfl⟩ := sphereProjection_surjective q
    exact ⟨z.val,z.property,characteristic_boundary z⟩

end ANNS.Projective
