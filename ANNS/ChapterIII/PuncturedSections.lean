module

public import ANNS.ChapterIII.PuncturedAtlas

/-! # ANNS III.2.79. The period as a complex-linear map on global sections, independent of off-domain representatives. -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}
namespace HarmonicSequence

open Atlas ANNS.ChapterIII.Pluriharmonic
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ComplexConjugate
attribute [local instance] OrderedCech.has_ext

open ANNS.ChapterIII.Pluriharmonic.Punctured
variable {F : ℂ → ℂ}

abbrev HH := Globals structureAtlas

def representative : HH →ₗ[ℂ] (ℂ → ℂ) where
  toFun s := planeExtend (W := punctured) fun z ↦ s.val ⟨z,mem_univ _⟩
  map_add' s t := by
    funext z
    by_cases hz : z ∈ punctured
    · simp only [planeExtend,GermCondition.extZero,Pi.add_apply,dite_eq_left hz]
      rfl
    simp [planeExtend,GermCondition.extZero,hz]
  map_smul' c s := by
    funext z
    by_cases hz : z ∈ punctured
    · simp only [planeExtend,GermCondition.extZero,Pi.smul_apply,dite_eq_left hz]
      rfl
    simp [planeExtend,GermCondition.extZero,hz]

theorem representative_eval (s : HH) (z : punctured) :
    representative s z = s.val ⟨z,mem_univ _⟩ :=
  planeExtend_eq (W := punctured) (fun w ↦ s.val ⟨w,mem_univ _⟩) z

theorem representative_on (s : HH) : On domain (representative s) := by
  apply (plane_pluri (W := punctured)).mp
  have h : (pluriharmonic structureAtlas).isSection (U := ⊤) s.val := s.property
  exact ((pluriharmonic structureAtlas).section_iff
    (g := fun z ↦ representative s z) (f := s.val) (U := ⊤)
    (fun z ↦ representative_eval s z.val)).mp h

theorem representative_section (s : HH) :
    sectionOf (on_plane (representative_on s)) = s :=
  Subtype.ext (funext fun z ↦ representative_eval s z.val)

theorem period_eq (hf : On domain F) :
    period (representative (sectionOf (on_plane hf))) = period F := by
  have he : EqOn (representative (sectionOf (on_plane hf))) F domain :=
    fun z hz ↦ representative_eval _ ⟨z,hz⟩
  exact circleIntegral.integral_congr zero_le_one fun z hz ↦
    Wirtinger.D_congr (he.eventuallyEq_of_mem (open_domain.mem_nhds (circle_subset hz))) 1

def periods : HH →ₗ[ℂ] ℂ where
  toFun s := period (representative s)
  map_add' s t := by
    have he := period_sub (representative_on (s+t)) (representative_on t)
    rw [← map_sub,add_sub_cancel_right] at he
    exact (sub_eq_iff_eq_add.mp he.symm)
  map_smul' c s := by
    rw [map_smul]
    exact period_smul (representative_on s) c

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
