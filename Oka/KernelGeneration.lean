module

public import Oka.SectionValues
public import Oka.SiteSections
public import Oka.ChartRelations

@[expose] public section
/-! A morphism from a finite free structure sheaf is a tuple of actual analytic functions. -/
section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Oka.SiteSections
noncomputable section
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open AnalyticSheaf
variable (D : Opens X) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
local notation "𝒪" => structureSheaf (E := E) D

abbrev sliceTop {Y : Type} [TopologicalSpace Y] (V : Opens Y) : Over V := Over.mk (𝟙 V)

def freeImageFunction
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (i : I) : X → ℂ :=
  functionOfSection D U (φ.val.app (op (sliceTop U))
    (freeBasisSection ((𝒪).over U) (sliceTop U) i))

omit [Fintype I] [DecidableEq I] in
theorem freeImageFunction_analytic
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (i : I) : ∀ p ∈ ambientOpen D U, HolNear E (freeImageFunction D U φ i) p :=
  holNear_section D U _

omit [Fintype I] [DecidableEq I] in
theorem freeImageFunction_value
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (W : Over U) (i : I) (p : W.left) :
    sectionValue p (φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i)) =
      freeImageFunction D U φ i p.val := by
  have he := freeHom_basis_res ((𝒪).over U) (SheafOfModules.unit ((𝒪).over U)) φ
    (Over.homMk W.hom : W ⟶ sliceTop U) i
  have h := congrArg (fun s : Section (E := E) D univ W.left => sectionValue p s) he
  change sectionValue ⟨p.val, W.hom.le p.property⟩
    (φ.val.app (op (sliceTop U)) (freeBasisSection ((𝒪).over U) (sliceTop U) i)) = _ at h
  rw [← h]
  exact (functionOfSection_value D U _ ⟨p.val, W.hom.le p.property⟩).symm

theorem freeImageFunction_relation
    (φ : SheafOfModules.free (R := (𝒪).over U) I ⟶ SheafOfModules.unit ((𝒪).over U))
    (W : Over U) (x : (SheafOfModules.free (R := (𝒪).over U) I).val.obj (op W))
    (hx : φ.val.app (op W) x = 0) (p : W.left) :
    ∑ i, freeImageFunction D U φ i p.val *
      sectionValue p (freeCoordinate ((𝒪).over U) W i x) = 0 := by
  have h := congrArg (sectionValue p) (freeHom_apply ((𝒪).over U) _ φ W x)
  rw [hx, map_zero, map_sum] at h
  have he (i : I) :
      sectionValue p (freeCoordinate ((𝒪).over U) W i x •
        φ.val.app (op W) (freeBasisSection ((𝒪).over U) W i)) =
      freeImageFunction D U φ i p.val * sectionValue p (freeCoordinate ((𝒪).over U) W i x) := by
    change sectionValue p (_ * _) = _
    rw [map_mul, freeImageFunction_value]
    exact mul_comm _ _
  simpa only [he] using h.symm

end
end Oka.SiteSections
end

/-! Analytic relation generators become sections of the categorical kernel. -/
section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Oka.SiteSections
noncomputable section
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open AnalyticSheaf
variable (D : Opens X) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
variable (φ : SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I ⟶ SheafOfModules.unit ((structureSheaf (E := E) D).over U))
variable {p : X} (A : LocalRelations E (freeImageFunction D U φ) p)

def relationOpen : Opens D := U ⊓ ⟨Subtype.val ⁻¹' A.domain,
  A.isOpen.preimage continuous_subtypeVal⟩

def relationObject : Over U := Over.mk (homOfLE (show relationOpen D U φ A ≤ U from inf_le_left))

def relationCoefficient (l : Fin A.count) (i : I) :
    Section (E := E) D univ (relationOpen D U φ A) :=
  sectionOfNear D (relationOpen D U φ A) (A.generator l i) (by
    rintro z ⟨q, hq, rfl⟩
    exact A.generator_analytic l i q.val hq.2)

def relationVector (l : Fin A.count) :
    (SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I).val.obj (op (relationObject D U φ A)) :=
  freeVector ((structureSheaf (E := E) D).over U) (relationObject D U φ A) (relationCoefficient D U φ A l)

theorem relationVector_condition (l : Fin A.count) :
    φ.val.app (op (relationObject D U φ A)) (relationVector D U φ A l) = 0 := by
  apply section_ext_value (U := relationOpen D U φ A)
  intro q
  rw [freeHom_apply ((structureSheaf (E := E) D).over U), map_sum, map_zero]
  have hterm (i : I) :
      sectionValue q (freeCoordinate ((structureSheaf (E := E) D).over U) (relationObject D U φ A) i
        (relationVector D U φ A l) • φ.val.app (op (relationObject D U φ A))
          (freeBasisSection ((structureSheaf (E := E) D).over U) (relationObject D U φ A) i)) =
        freeImageFunction D U φ i q.val * A.generator l i q.val := by
    change sectionValue q (_ * _) = _
    rw [map_mul]
    erw [freeImageFunction_value D U φ (relationObject D U φ A) i q]
    change sectionValue q (freeCoordinate ((structureSheaf (E := E) D).over U)
      (relationObject D U φ A) i
      (freeVector ((structureSheaf (E := E) D).over U) (relationObject D U φ A)
        (relationCoefficient D U φ A l))) * _ = _
    rw [freeCoordinate_vector]
    change A.generator l i q.val * _ = _
    exact mul_comm _ _
  simpa only [hterm] using A.relation l q.val q.property.2

def relationKernelSection (l : Fin A.count) :
    (kernel φ).val.obj (op (relationObject D U φ A)) :=
  (exists_kernelSection φ _ (relationVector D U φ A l)
    (relationVector_condition D U φ A l)).choose

theorem relationKernelSection_inclusion (l : Fin A.count) :
    kernelInclusion φ _ (relationKernelSection D U φ A l) = relationVector D U φ A l :=
  (exists_kernelSection φ _ (relationVector D U φ A l)
    (relationVector_condition D U φ A l)).choose_spec

end
end Oka.SiteSections
end

/-! Oka I's uniform analytic relations generate the actual kernel sheaf locally. -/
section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff
namespace Oka.SiteSections
noncomputable section
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open AnalyticSheaf
variable (D : Opens X) (U : Opens D) {I : Type} [Fintype I] [DecidableEq I]
variable (φ : SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I ⟶ SheafOfModules.unit ((structureSheaf (E := E) D).over U))
variable {p : X} (A : LocalRelations E (freeImageFunction D U φ) p)

theorem relationKernelSection_locally_span
    (W : Over (relationObject D U φ A)) (t : (kernel φ).val.obj (op W.left))
    (q : D) (hq : q ∈ W.left.left) :
    ∃ (T : Over (relationObject D U φ A)) (j : T ⟶ W), q ∈ T.left.left ∧
      res (kernel φ) j.left t ∈ Submodule.span (((structureSheaf (E := E) D).over U).obj.obj (op T.left))
        (Set.range (fun l => res (kernel φ) T.hom (relationKernelSection D U φ A l))) := by
  let x := kernelInclusion φ W.left t
  let g (i : I) := functionOfSection D W.left.left (freeCoordinate ((structureSheaf (E := E) D).over U) W.left i x)
  have hg (i : I) : HolNear E (g i) q.val :=
    holNear_section D W.left.left _ q.val ⟨q, hq, rfl⟩
  have hqA : q.val ∈ A.domain := (W.hom.left.le hq).2
  have hrel : ∀ᶠ z in 𝓝 q.val, ∑ i, freeImageFunction D U φ i z * g i z = 0 := by
    filter_upwards [(ambientOpen D W.left.left).isOpen.mem_nhds ⟨q, hq, rfl⟩] with z hz
    obtain ⟨r, hr, rfl⟩ := hz
    have he := freeImageFunction_relation D U φ W.left x
      (kernelInclusion_condition φ W.left t) ⟨r, hr⟩
    have hgv (i : I) : g i r.val =
        sectionValue ⟨r, hr⟩ (freeCoordinate ((structureSheaf (E := E) D).over U) W.left i x) :=
      functionOfSection_value D W.left.left _ ⟨r, hr⟩
    simpa only [hgv] using he
  obtain ⟨c, hc, he⟩ := A.local_combination q.val hqA g hg hrel
  have hca : ∀ᶠ z in 𝓝 q.val, ∀ l, HolNear E (c l) z :=
    Filter.eventually_all.mpr (fun l => (hc l).eventually_nhds)
  obtain ⟨B, hBsub, hB, hqB⟩ := mem_nhds_iff.mp (hca.and he)
  let Topen : Opens D := W.left.left ⊓ ⟨Subtype.val ⁻¹' B, hB.preimage continuous_subtypeVal⟩
  let Tbase : Over U := Over.mk (homOfLE (show Topen ≤ U from inf_le_left.trans W.left.hom.le))
  let T : Over (relationObject D U φ A) :=
    Over.mk (Over.homMk (homOfLE (show Topen ≤ (relationObject D U φ A).left from
      inf_le_left.trans W.hom.left.le)) : Tbase ⟶ relationObject D U φ A)
  let j : T ⟶ W := Over.homMk (Over.homMk (homOfLE inf_le_left))
  let cs (l : Fin A.count) : Section (E := E) D univ Topen :=
    sectionOfNear D Topen (c l) (by
      rintro z ⟨r, hr, rfl⟩
      exact (hBsub hr.2).1 l)
  refine ⟨T, j, ⟨hq, hqB⟩, ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨cs, ?_⟩
  apply kernelInclusion_injective φ T.left
  rw [map_sum]
  apply free_section_ext ((structureSheaf (E := E) D).over U) T.left
  intro i
  change (freeProjection ((structureSheaf (E := E) D).over U) i).val.app (op T.left) _ = _
  rw [map_sum]
  apply section_ext_value (U := Topen)
  intro r
  rw [map_sum]
  have hterm (l : Fin A.count) :
      sectionValue r ((freeProjection ((structureSheaf (E := E) D).over U) i).val.app (op T.left)
        (kernelInclusion φ T.left
          (cs l • res (kernel φ) T.hom (relationKernelSection D U φ A l)))) =
        c l r.val * A.generator l i r.val := by
    rw [map_smul, map_smul, kernelInclusion_res, relationKernelSection_inclusion]
    change sectionValue r (cs l *
      (show Section (E := E) D univ Topen from
        freeCoordinate ((structureSheaf (E := E) D).over U) T.left i
          (res (SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I)
            T.hom (relationVector D U φ A l)))) = _
    rw [map_mul, freeCoordinate_res]
    change c l r.val * sectionValue r (((structureSheaf (E := E) D).over U).obj.map T.hom.op
      (freeCoordinate ((structureSheaf (E := E) D).over U) (relationObject D U φ A) i
        (freeVector ((structureSheaf (E := E) D).over U) _ _))) = _
    rw [freeCoordinate_vector]
    rfl
  simp only [hterm]
  rw [kernelInclusion_res]
  change _ = sectionValue r (freeCoordinate ((structureSheaf (E := E) D).over U) T.left i
    (res (SheafOfModules.free (R := (structureSheaf (E := E) D).over U) I) j.left x))
  rw [freeCoordinate_res]
  have hv : sectionValue r (((structureSheaf (E := E) D).over U).obj.map j.left.op
      (freeCoordinate ((structureSheaf (E := E) D).over U) W.left i x)) = g i r.val := by
    exact (functionOfSection_value D W.left.left _ ⟨r.val, r.property.1⟩).symm
  rw [hv]
  exact ((hBsub r.property.2).2 i).symm

def relationGeneratingSections :
    ((kernel φ).over (relationObject D U φ A)).GeneratingSections :=
  overGeneratingSections_of_locally_span (kernel φ) (relationObject D U φ A)
    (relationKernelSection D U φ A) (relationKernelSection_locally_span D U φ A)

instance relationGeneratingSections_finite :
    (relationGeneratingSections D U φ A).IsFiniteType where
  finite := inferInstanceAs (Finite (Fin A.count))

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem kernel_isFiniteType : (kernel φ).IsFiniteType := by
  apply isFiniteType_over_of_generators
  intro q hq
  obtain ⟨A⟩ := exists_localRelations (freeImageFunction D U φ) q.val
    (fun i => freeImageFunction_analytic D U φ i q.val ⟨q, hq, rfl⟩)
  exact ⟨relationObject D U φ A, ⟨hq, A.point_mem⟩,
    relationGeneratingSections D U φ A, inferInstance⟩

end
end Oka.SiteSections
end
