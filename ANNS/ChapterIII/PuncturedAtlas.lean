module

public import ANNS.ChapterIII.PluriharmonicLine
public import ANNS.ChapterIII.HarmonicObstruction
public import ANNS.ChapterIII.PuncturedPlaneDecomposition

/-! # ANNS III.2.79. Comparison with the sheaf sequence on the actual punctured complex line. -/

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

open GermCondition

abbrev punctured : Opens ℂ := ⟨domain,open_domain⟩
abbrev space := TopCat.of punctured
abbrev structureAtlas : Atlas space := planeOpen punctured

abbrev planeExtend {W : Opens ℂ} (g : W → ℂ) : ℂ → ℂ :=
  extZero (X := TopCat.of ℂ) (U := W) g

theorem planeExtend_eq {W : Opens ℂ} (g : W → ℂ) (z : W) : planeExtend g z = g z :=
  extZero_eq (X := TopCat.of ℂ) (U := W) g z

theorem plane_split {W : Opens ℂ} {u : ℂ → ℂ} :
    (planeOpen W).SplitOn (fun y ↦ u y) univ ↔ Splits W u := by
  constructor
  · rintro ⟨g,k,hg,hk,he⟩
    refine ⟨planeExtend g,planeExtend k,?_,?_,?_⟩
    · intro z hz
      have h : (planeOpen W).Good (fun w ↦ planeExtend g w) ⟨z,hz⟩ :=
        (hg _ (mem_univ _)).congr (Filter.Eventually.of_forall fun w ↦ (planeExtend_eq g w).symm)
      exact plane_good.mp h
    · intro z hz
      have h : (planeOpen W).Good (fun w ↦ conj (planeExtend k w)) ⟨z,hz⟩ :=
        Good.congr (hk _ (mem_univ _)) (Filter.Eventually.of_forall fun w ↦
          congrArg (starRingEnd ℂ) (planeExtend_eq k w).symm)
      exact (plane_good (u := fun w ↦ conj (planeExtend k w))).mp h
    intro z hz
    exact (he (mem_univ (⟨z,hz⟩ : W))).trans
      (congrArg₂ (· + ·) (planeExtend_eq g ⟨z,hz⟩).symm (planeExtend_eq k ⟨z,hz⟩).symm)
  rintro ⟨g,k,hg,hk,he⟩
  exact ⟨fun z ↦ g z,fun z ↦ k z,fun z _ ↦ plane_good.mpr (hg z z.property),
    fun z _ ↦ (plane_good (u := fun w ↦ conj (k w))).mpr (hk z z.property),
    fun z _ ↦ he z.property⟩

theorem on_plane (hf : On domain F) : structureAtlas.PluriharmonicOn (fun z ↦ F z) univ :=
  plane_pluri.mpr hf

theorem obstruction_period (hf : On domain F) :
    obstruction structureAtlas (sectionOf (on_plane hf)) = 0 ↔ period F = 0 := by
  rw [← split_iff_zero,← split_iff_period hf]
  exact plane_split

end HarmonicSequence

end ANNS.ChapterIII.ComplexGeometry
