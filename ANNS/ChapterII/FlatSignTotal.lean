module

public import ANNS.ChapterII.FlatSignTop

/-! # ANNS II.3.65, II.3.83 and A.1.5. From actual derived cohomology to the total complex. -/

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


abbrev globalZ (m : ℕ) := (Γ M).obj ((forms c hc A).K.cycles m)

def cycle (m : ℕ) (s : globalZ c hc A m) : TopCycle c hc A m :=
  ⟨(forms c hc A).globalValue m s, by
    have e := (forms c hc A).K.iCycles_d m (m+1)
    have e' : (Γ M).map ((forms c hc A).K.iCycles m) ≫
        (Γ M).map ((forms c hc A).K.d m (m+1)) = 0 := by
      rw [← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_zero]
    rw [Diagram.K_d] at e'
    exact ConcreteCategory.congr_hom e' s⟩

variable (hu : iSup U = ⊤)

theorem derived_steps {n : ℕ} (z : CechSign.C (flatSheaf c hc A) U (n+1))
    (hz : d (CechSign.ab (flatSheaf c hc A)) U (n+1) z = 0)
    (s : globalZ c hc A (n+1))
    (st : CechSign.Steps (forms c hc A).K U 0 n
      (CechSign.push U (forms c hc A).ι (n+1) z) n s) :
    example_3_65_forms c hc A (n+1) (CechSign.via hu (flatSheaf c hc A) (n+1) (cl z hz)) =
      ResolutionSign.sign (n+1) • topClass c hc A (n+1) (cycle c hc A _ s) := by
  have e := (forms c hc A).ordinary_steps (forms_resolution c hc A) hu z hz s
    (cycle c hc A _ s) rfl st
  unfold example_3_65_forms
  rw [LinearEquiv.trans_apply,e]
  exact map_zsmul (NativeOpenFlat.topCohomologyEquiv c hc A (n+1)) _ _

open FirstQuadrant ResolutionSign

theorem total_steps {n : ℕ} (z : CechSign.C (flatSheaf c hc A) U (n+1))
    (hz : d (CechSign.ab (flatSheaf c hc A)) U (n+1) z = 0)
    (w : TotalCycle c hc A U (n+1))
    (hw : w.val = entry c hc A U 0 (n+1)
      (CechSign.push U (forms c hc A).ι (n+1) z)) :
    globalTotalEquiv c hc A U hu (n+1)
        (example_3_65_forms c hc A (n+1)
          (CechSign.via hu (flatSheaf c hc A) (n+1) (cl z hz))) =
      totalClass c hc A U (n+1) w := by
  obtain ⟨s,st⟩ := descent c hc A U hu z hz
  obtain ⟨b,hb,hdb⟩ := telescope c hc A U st (zero_add n)
  obtain ⟨y,hy,hey⟩ := global_representative c hc A U hu _ (cycle c hc A _ s)
  rw [derived_steps c hc A U hu z hz s st, map_zsmul,hey,← map_zsmul]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  apply Eq.symm
  apply (Submodule.Quotient.eq _).mpr
  have hm : b ∈ diagonal (Terms c hc A U) (((n+1 : ℕ) : ℤ) - 1) := by
    simpa using hb
  refine ⟨⟨b, hm⟩, Subtype.ext ?_⟩
  change (signedDiagram c hc A U).d b = w.val - sign (n+1) • y.val
  rw [hw,hy]
  exact hdb

theorem derived_zero (s : (Γ M).obj (flatSheaf c hc A)) :
    example_3_65_forms c hc A 0
      ((Γ M).toRightDerivedZero.app (flatSheaf c hc A) s) =
      topClass c hc A 0 ⟨(forms c hc A).value s,(forms c hc A).value_closed s⟩ := by
  let F := Γ M
  let K := (forms c hc A).K
  let h := smooth_term_acyclic 𝓘(ℝ,E) M ⊤ (forms_resolution c hc A)
  let y := F.map (h.augmentation F).hom s
  have e := ConcreteCategory.congr_hom (ResolutionSign.zero_compare F h) s
  have e' : (forms c hc A).globalValue 0 y = (forms c hc A).value s := by
    have hh : F.map (h.augmentation F).hom ≫ F.map (K.iCycles 0) =
        F.map (forms c hc A).ι := by
      rw [← F.map_comp, ResolutionSign.augmentation_i]
    exact ConcreteCategory.congr_hom hh s
  have hh := (forms c hc A).globalClass 0 y
    ⟨(forms c hc A).value s, (forms c hc A).value_closed s⟩ e'
  exact congrArg (NativeOpenFlat.topCohomologyEquiv c hc A 0)
    ((congrArg ((forms c hc A).globalModel.homology (forms c hc A).sq 0) e).trans hh)

end ANNS.ChapterII.LocalDeRham.Descent
