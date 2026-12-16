module

public import ANNS.ChapterII.PrimitiveSmooth
public import ANNS.ChapterI.ManifoldZeroCohomology

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Turn the given local scalar primitives into genuine degree-zero forms. -/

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

open ContinuousAlternatingMap

def scalar (g : M → ℂ) : ManifoldExteriorDerivative.Section (E := E) (M := M) 0 :=
  fun x ↦ constOfIsEmpty ℝ E (Fin 0) (g x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem scalar_coordinate (g : M → ℂ) (e : OpenPartialHomeomorph M E) :
    ManifoldExteriorDerivative.coordinate e (scalar E g) =
      fun y ↦ constOfIsEmpty ℝ E (Fin 0) (g (e.symm y)) := by
  funext y
  ext v
  rfl

def localZero (W : Opens M) (g : M → ℂ)
    (hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g W) (hz : ∀ x, x ∉ W → g x = 0) :
    Open.Space A₀ W 0 := by
  refine fromScalarOpenSection c₀ hc₀ A₀ ht₀ W (scalar E g) ?_ ?_
  · intro j
    rw [scalar_coordinate]
    have hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (g ∘ ((A₀).chart j).symm) (Open.domain A₀ W j) :=
      hg.comp ((contMDiffOn_symm_of_mem_maximalAtlas ((A₀).modelCover.chart_smooth j)).mono
        (show (Open.domain A₀ W j : Set E) ⊆ _ from fun _ h ↦ h.1))
        (fun _ h ↦ h.2)
    exact (constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.mp hd)
  · intro x hx
    ext u
    exact hz x hx

omit [T2Space M] in
theorem localZero_value (W : Opens M) (g : M → ℂ)
    (hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g W) (hz : ∀ x, x ∉ W → g x = 0)
    (x : M) : (localZero E W g hg hz).val x (fun i : Fin 0 ↦ i.elim0) 0 = g x := rfl

end ANNS.ChapterII.Primitive.LogForm
