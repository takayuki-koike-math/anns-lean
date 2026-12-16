module

public import ANNS.ChapterII.LogFormBranches
public import ANNS.ChapterII.LogFormDifferential

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Differentiate the normalized exponential, tracking the negative sign of the Čech primitives. -/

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

open ANNS.LineClass SmoothExponentialSequence

def negExp (z : ℂ) : ℂ := Complex.exp (-z * period)

theorem negExp_deriv (z : ℂ) :
    HasDerivAt negExp (negExp z * (-period)) z := by
  unfold negExp
  simpa only [Pi.neg_apply,neg_mul,one_mul] using
    (((hasDerivAt_id' z).neg.mul_const period).cexp)

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem logarithmic (F g : M → ℂ) (x : M) (hg : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x)
    (h : F =ᶠ[𝓝 x] negExp ∘ g) (v : TangentSpace 𝓘(ℝ,E) x) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x v =
      -((show ℂ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) F x v) / (period * F x)) := by
  have he := (negExp_deriv (g x)).hasFDerivAt.restrictScalars ℝ
  rw [h.mfderiv_eq,mfderiv_comp x he.differentiableAt.mdifferentiableAt hg,
    mfderiv_eq_fderiv,he.fderiv,h.eq_of_nhds]
  let a : ℂ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) g x v
  have hn : negExp (g x) ≠ 0 := Complex.exp_ne_zero _
  have hp := period_ne
  change a = -(a * (negExp (g x) * -period) / (period * negExp (g x)))
  field_simp

variable (b : A (scalars E M) U 0) (F : M → ℂ)

def Branches : Prop :=
  ∀ (i : κ) (x : M), x ∈ U i → Complex.exp (ev b (fun _ ↦ i) x * period) = F x

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
theorem neg_exp_eq (h : Branches E U b F) (i : κ) (x : M) (hx : x ∈ U i) :
    F =ᶠ[𝓝 x] negExp ∘ (fun y ↦ -ev b (fun _ ↦ i) y) := by
  filter_upwards [(U i).isOpen.mem_nhds hx] with y hy
  rw [Function.comp_apply,negExp,neg_neg]
  exact (h i y hy).symm

end ANNS.ChapterII.Primitive.LogForm
