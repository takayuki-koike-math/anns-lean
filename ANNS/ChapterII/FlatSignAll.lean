module

public import ANNS.ChapterII.FlatSignTotal

/-! # ANNS II.3.65, II.3.83 and A.1.5. The arbitrary cover formula including degree zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Descent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech.Comparison NativeCechForms NativeCechFlat
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {ι : Type} (U : ι → Opens M)


variable (hu : iSup U = ⊤)

theorem total_steps_zero (z : CechSign.C (flatSheaf c hc A) U 0)
    (hz : d (CechSign.ab (flatSheaf c hc A)) U 0 z = 0)
    (w : TotalCycle c hc A U 0)
    (hw : w.val = entry c hc A U 0 0 (CechSign.push U (forms c hc A).ι 0 z)) :
    globalTotalEquiv c hc A U hu 0
        (example_3_65_forms c hc A 0 (CechSign.via hu (flatSheaf c hc A) 0 (cl z hz))) =
      totalClass c hc A U 0 w := by
  obtain ⟨s,hs⟩ := (OrderedCech.gluing _ U hu z hz).exists
  change CechSign.aug (flatSheaf c hc A) U s = z at hs
  subst z
  rw [CechSign.push_aug] at hw
  let a : TopCycle c hc A 0 := ⟨(forms c hc A).value s, (forms c hc A).value_closed s⟩
  obtain ⟨y,hy,hey⟩ := global_representative c hc A U hu 0 a
  rw [CechSign.via_zero]
  erw [derived_zero, hey]
  exact congrArg (totalClass c hc A U 0) (Subtype.ext (hy.trans hw.symm))

theorem total_formula (m : ℕ) (z : CechSign.C (flatSheaf c hc A) U m)
    (hz : d (CechSign.ab (flatSheaf c hc A)) U m z = 0)
    (w : TotalCycle c hc A U m)
    (hw : w.val = entry c hc A U 0 m (CechSign.push U (forms c hc A).ι m z)) :
    globalTotalEquiv c hc A U hu m
        (example_3_65_forms c hc A m (CechSign.via hu (flatSheaf c hc A) m (cl z hz))) =
      totalClass c hc A U m w := by
  cases m with
  | zero => exact total_steps_zero c hc A U hu z hz w hw
  | succ n => exact total_steps c hc A U hu z hz w hw

end ANNS.ChapterII.LocalDeRham.Descent
