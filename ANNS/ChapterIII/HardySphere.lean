module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # ANNS III.1, pp.359–361. Surface measure and unitary invariance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

abbrev W (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

abbrev S (ι : Type) [Fintype ι] := ↥(sphere (0 : W ι) 1)

/-- Surface area on the Euclidean unit sphere, with the polar integration normalization. -/
abbrev area (ι : Type) [Fintype ι] : Measure (S ι) := (volume : Measure (W ι)).toSphere

theorem sphere_norm (z : S ι) : ‖(z : W ι)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using z.property

theorem real_dim (ι : Type) [Fintype ι] : Module.finrank ℝ (W ι) = 2 * Fintype.card ι := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (W ι)]
  simp [W]

theorem area_univ (ι : Type) [Fintype ι] [Nonempty ι] :
    (area ι).real univ = 2 * Real.pi ^ Fintype.card ι / (Fintype.card ι - 1).factorial := by
  have hm := Fintype.card_pos (α := ι)
  rw [Measure.toSphere_real_apply_univ,Measure.real,
    InnerProductSpace.volume_ball_of_dim_even (real_dim ι),real_dim]
  simp only [ENNReal.ofReal_one,one_pow,one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hf : (Fintype.card ι).factorial =
      Fintype.card ι * (Fintype.card ι - 1).factorial := by
    simpa only [Nat.sub_add_cancel hm] using Nat.factorial_succ (Fintype.card ι - 1)
  rw [hf]
  push_cast
  field_simp

abbrev UnitaryMap (ι : Type) [Fintype ι] := (W ι) ≃ₗᵢ[ℂ] (W ι)

def asReal (L : UnitaryMap ι) : W ι ≃ₗᵢ[ℝ] W ι where
  toLinearEquiv := L.toLinearEquiv.restrictScalars ℝ
  norm_map' := L.norm_map

def rotate (L : UnitaryMap ι) : S ι ≃ₜ S ι where
  toFun z := ⟨L z,by rw [mem_sphere,dist_zero_right,L.norm_map,sphere_norm]⟩
  invFun z := ⟨L.symm z,by rw [mem_sphere,dist_zero_right,L.symm.norm_map,sphere_norm]⟩
  left_inv z := Subtype.ext (L.symm_apply_apply _)
  right_inv z := Subtype.ext (L.apply_symm_apply _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rotate_apply (L : UnitaryMap ι) (z : S ι) : (rotate L z).val = L z := rfl

theorem cone_preimage (L : UnitaryMap ι) (A : Set (S ι)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (rotate L ⁻¹' A)) =
      (asReal L) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
  ext x
  rw [mem_preimage,Set.mem_smul,Set.mem_smul]
  constructor
  · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨t,ht,_,⟨rotate L y,hy,rfl⟩,(map_smul (asReal L) t y.val).symm⟩
  · rintro ⟨t,ht,_,⟨y,hy,rfl⟩,e⟩
    refine ⟨t,ht,_,⟨(rotate L).symm y,by simpa using hy,rfl⟩,?_⟩
    apply (asReal L).injective
    rw [map_smul,← e]
    exact congrArg (t • ·) (L.apply_symm_apply _)

theorem rotate_preserving (L : UnitaryMap ι) :
    MeasurePreserving (rotate L) (area ι) (area ι) := by
  refine ⟨(rotate L).measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (rotate L).measurable hA,
    Measure.toSphere_apply' _ ((rotate L).measurable hA),Measure.toSphere_apply' _ hA,
    cone_preimage,(asReal L).measurePreserving.measure_preimage_emb
      (asReal L).toHomeomorph.measurableEmbedding]

theorem integral_rotate {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : UnitaryMap ι) (f : S ι → B) :
    (∫ z, f (rotate L z) ∂area ι) = ∫ z, f z ∂area ι :=
  (rotate_preserving L).integral_comp (rotate L).measurableEmbedding f

end ANNS.ChapterIII.Hardy
