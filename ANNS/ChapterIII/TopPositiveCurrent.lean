module

public import ANNS.ChapterIII.HomogeneousCurrents

/-! # ANNS III.1.6. The coefficient of the top positive volume is exactly a positive measure -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 730000

namespace ANNS.ChapterIII.Bidegree.MeasureCoefficients

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open MeasureTheory Matrix Positivity OneOne
open scoped ComplexOrder ENNReal NNReal Matrix

variable {U : Opens (H n)} {μ ν : Measure (H n)} {f g : H n → ℂ}

open TensorProduct
variable {S : Field (Current U) n}

theorem zero_rows {A : H n → Matrix (Fin 0) (Fin n) ℂ}
    (hA : SmoothRows U A) (φ : Test U) :
    topTest (Bidegree.volume n) (rowTest hA φ) = φ := by
  apply test_ext
  intro x hx
  rw [topTest_apply _ _ hx,rowTest_apply hA φ hx]
  have he : test (A x) = 1 := by simp [test,pair,word_zero]
  rw [he,mul_smul_comm,mul_one,map_smul,density_volume,smul_eq_mul,mul_one]

theorem top_action (hs : S ∈ forms (Current U) n n n)
    {A : H n → Matrix (Fin 0) (Fin n) ℂ} (hA : SmoothRows U A) (φ : Test U) :
    action U S (rowTest hA φ) = component (M := Current U) (density n) S φ := by
  conv_lhs => rw [← top_recover hs]
  rw [action_pure,zero_rows]

theorem top_measure_iff (hs : S ∈ forms (Current U) n n n) :
    NonnegativeTests 0 S ↔ IsPositiveMeasure U (component (M := Current U) (density n) S) := by
  simp only [NonnegativeTests,top_action hs]
  exact ⟨fun h ↦ h (fun _ ↦ 0) (fun _ _ ↦ contDiffOn_const),fun h _ _ ↦ h⟩

def StrongTop (S : Field (Current U) n) : Prop :=
  ∃ μ : Measure (H n), IsFiniteMeasure μ ∧ ∃ f : H n → ℂ,
    Represents U μ (component (M := Current U) (density n) S) f ∧
      ∀ᵐ x ∂μ.restrict U, StrongAt n (f x • Bidegree.volume n)

theorem remark_1_6_current_top (hs : S ∈ forms (Current U) n n n) :
    StrongTop S ↔ NonnegativeTests 0 S := by
  rw [top_measure_iff hs]
  constructor
  · rintro ⟨μ,_,f,hf,hp⟩
    exact hf.positive (hp.mono fun x hx ↦ (top_semipositive _).mp (hx.weak rfl))
  · intro h
    obtain ⟨μ,hi,g,hg,hp⟩ := common_densities
      (S := fun _ : Unit ↦ component (M := Current U) (density n) S) (fun _ ↦ h)
    refine ⟨μ,hi,g (),hg (),?_⟩
    exact Eventually.of_forall fun x ↦ (remark_1_6_top _).mpr ((top_semipositive _).mpr (hp () x))

theorem top_real (hs : S ∈ forms (Current U) n n n) (h : NonnegativeTests 0 S) :
    barField (barCurrent U) S = S := by
  have hp := (top_measure_iff hs).mp h
  have hr : barCurrent U (component (M := Current U) (density n) S) = component (M := Current U) (density n) S := by
    apply ContinuousLinearMap.ext
    intro φ
    exact (congrArg conj (hp.conjugate φ)).trans (conj_conj _)
  rw [← top_recover hs,barField_basic,hr,volume_one,test,bar_pair]

end ANNS.ChapterIII.Bidegree.MeasureCoefficients
