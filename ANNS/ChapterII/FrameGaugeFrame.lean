module

public import ANNS.ChapterII.FrameGaugeOpen

/-! # ANNS II.3.65, II.3.73. The nonvanishing parallel section recovered from a choice of gauge. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Gauge

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B]
    [DistribMulAction B (Fin 1 → ℂ)] [SMulCommClass B ℂ (Fin 1 → ℂ)]
    [ContinuousSMul B (Fin 1 → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (c.NativeFiber (F := Fin 1 → ℂ) hc)) (g : c.LocalFlatGauge ⊤)

open NativeIdentityCanonical NativeIdentityFlat Bundle
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1


abbrev unitFrame := identityFrame c₀ hc₀ A₀ ht₀

def sectionIn (U : Opens M) := (localForms c hc A g U 0).symm
  ((unitFrame (M := M) (E := E)).sec U).val

omit [T2Space M] in
theorem section_d (U : Opens M) : NativeOpenFlat.d c hc A U 0 (sectionIn c hc A g U) = 0 := by
  apply (localForms c hc A g U 1).injective
  rw [localForms_d, sectionIn, LinearEquiv.apply_symm_apply, map_zero]
  exact ((unitFrame (M := M) (E := E)).sec U).property

def frame : (forms c hc A).Frame where
  sec U := ⟨sectionIn c hc A g U, section_d c hc A g U⟩
  res := by
    intro V U i
    apply (localForms c hc A g V 0).injective
    change localForms c hc A g V 0 (Open.restriction A V U i (sectionIn c hc A g U)) =
      localForms c hc A g V 0 (sectionIn c hc A g V)
    rw [localForms_restrict,sectionIn,sectionIn,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact (unitFrame (M := M) (E := E)).res i
  nonzero U h := by
    intro hz
    apply (unitFrame (M := M) (E := E)).nonzero U h
    exact ((localForms c hc A g U 0).apply_symm_apply _).symm.trans
      ((congrArg (localForms c hc A g U 0) hz).trans (map_zero _))

omit [T2Space M] in
theorem section_value (U : Opens M) (x : M) (hx : x ∈ U)
    (v : Fin 0 → TangentSpace 𝓘(ℝ,E) x) :
    g.nativeEquiv hc x ((sectionIn c hc A g U).val x v) = 1 := by
  rw [← localForms_apply,sectionIn,LinearEquiv.apply_symm_apply]
  exact constantForm_apply c₀ hc₀ A₀ ht₀ U 1 hx v

theorem frame_map :
    (frameIso c hc A (frame c hc A g)).hom ≫ (toLine c hc A g).onKernel =
      (identityFrameIso c₀ hc₀ A₀ ht₀).hom := by
  let s := frame c hc A g
  let u := unitFrame (M := M) (E := E)
  let φ := toLine c hc A g
  change s.map ≫ φ.onKernel = u.map
  rw [Diagram.Frame.map,Diagram.Frame.map,SheafOfModules.unitHomEquiv_symm_comp]
  apply congrArg (forms c₀ hc₀ A₀).H0.unitHomEquiv.symm
  apply Subtype.ext
  funext W
  let V := W.unop
  apply (forms c₀ hc₀ A₀).value_injective V
  change (forms c₀ hc₀ A₀).value (U := V) (φ.onKernel.val.app (op V)
    (((forms c hc A).sectionsEquiv V).symm (s.sec V))) =
    (forms c₀ hc₀ A₀).value (U := V) (((forms c₀ hc₀ A₀).sectionsEquiv V).symm (u.sec V))
  rw [φ.onKernel_value,← Diagram.sectionsEquiv_val,← Diagram.sectionsEquiv_val,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact (localForms c hc A g V 0).apply_symm_apply _

end ANNS.ChapterII.LocalDeRham.Gauge
