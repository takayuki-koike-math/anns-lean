module

public import ANNS.ChapterIII.ClutchingData

/-! # ANNS III.2.25. Restrictions from either disk have zero winding, without a smoothness assumption -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass


open unitInterval

def shrink (i : Fin 2) (p : I × Ann) :=
  affinePoint i (p.1.val • coord i (annulusMap p.2))

theorem shrink_mem (i : Fin 2) (p : I × Ann) : shrink i p ∈ small i := by
  apply (inside _).mpr
  have h : ‖coord i (annulusMap p.2)‖ < 2 := (annulus_small i p.2).2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2) h

theorem shrink_zero (i : Fin 2) (z : Ann) : shrink i (0,z) = affinePoint i 0 := by
  simp [shrink]

theorem shrink_one (i : Fin 2) (z : Ann) : shrink i (1,z) = annulusMap z := by
  change affinePoint i ((1:ℝ) • _) = _
  rw [one_smul,affine_coord (annulusMap_mem i z)]

theorem shrink_cont (i : Fin 2) : Continuous (shrink i) :=
  (affine_cont _).comp ((continuous_subtypeVal.comp continuous_fst).smul
    (((coord_cont i).comp_continuous annulusMap_cont (annulusMap_mem i)).comp continuous_snd))

theorem disk_log (i : Fin 2) (f : Space 1 → ℂˣ) (hf : ContinuousOn f (small i)) :
    ∃ l : C(Ann,ℂ), ∀ z : Ann, Exp (l z) = f (annulusMap z) := by
  obtain ⟨a,ha⟩ := exp_surjective (f (affinePoint i 0))
  obtain ⟨L,hL,eL,_⟩ := log_lift (f ∘ shrink i)
    (hf.comp_continuous (shrink_cont i) (shrink_mem i)) a
    (fun z ↦ by rw [Function.comp_apply,shrink_zero,ha])
  refine ⟨⟨fun z ↦ L (1,z),hL.comp (continuous_const.prodMk continuous_id)⟩,fun z ↦ ?_⟩
  exact (eL (1,z)).trans (congrArg f (shrink_one i z))


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
