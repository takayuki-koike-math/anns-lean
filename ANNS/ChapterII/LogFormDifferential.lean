module

public import ANNS.ChapterII.LogFormFunctions
public import ANNS.ChapterI.ChartTangentMaps

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Identify the connection of a local scalar function with its intrinsic manifold derivative. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open ChartTangentMaps ManifoldExteriorDerivative ContinuousAlternatingMap
variable (W : Opens M) (g : M → ℂ)
    (hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g W) (hz : ∀ x, x ∉ W → g x = 0)

abbrev differentialZero :=
  toScalarSection c₀ hc₀ (NativeOpenFlat.d c₀ hc₀ A₀ W 0 (localZero E W g hg hz)).val

omit [T2Space M] in
theorem chart_deriv (j : (A₀).Index) {y : E} (hy : y ∈ Open.domain A₀ W j)
    (v : Fin 1 → E) :
    ManifoldExteriorDerivative.coordinate ((A₀).chart j) (differentialZero E W g hg hz) y v =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g (((A₀).chart j).symm y)
        (inverseTangent ((A₀).chart j) y (v 0)) := by
  have hr := mfderiv_comp y
    ((hg.contMDiffAt (W.isOpen.mem_nhds hy.2)).mdifferentiableAt (by simp))
    ((chart_mdifferentiable ((A₀).chart j) ((A₀).modelCover.chart_smooth j)).symm.mdifferentiableAt hy.1)
  rw [mfderiv_eq_fderiv] at hr
  have hs : toScalarSection c₀ hc₀ (localZero E W g hg hz).val = scalar E g :=
    toScalar_fromScalar c₀ hc₀ _
  rw [differentialZero,toScalar_open_d_coordinate c₀ hc₀ A₀ ht₀ W _ j hy,hs,
    scalar_coordinate,extDeriv_constOfIsEmpty]
  exact congrArg (fun L ↦ L (v 0)) hr

omit [T2Space M] in
theorem differentialZero_apply (x : M) (hx : x ∈ W)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,E) x) :
    differentialZero E W g hg hz x v = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x (v 0) := by
  obtain ⟨j,hj⟩ := (A₀).modelCover.covers x
  let e := (A₀).chart j
  have hh (y : E) (hy : y ∈ Open.domain A₀ W j)
      (w : Fin 1 → TangentSpace 𝓘(ℝ,E) (e.symm y)) :
      differentialZero E W g hg hz (e.symm y) w =
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g (e.symm y) (w 0) := by
    let S := inverseTangentEquiv e ((A₀).modelCover.chart_smooth j) hy.1
    have he := chart_deriv E W g hg hz j hy (S.symm ∘ w)
    rw [ManifoldExteriorDerivative.coordinate,compContinuousLinearMap_apply] at he
    have hw : inverseTangent e y ∘ (S.symm ∘ w) = w :=
      funext fun _ ↦ S.apply_symm_apply _
    rwa [hw,show inverseTangent e y ((S.symm ∘ w) 0) = w 0 from S.apply_symm_apply _] at he
  have h := hh (e x) ⟨e.map_source hj,show e.symm (e x) ∈ W by rwa [e.left_inv hj]⟩
  rw [e.left_inv hj] at h
  exact h v

end ANNS.ChapterII.Primitive.LogForm
