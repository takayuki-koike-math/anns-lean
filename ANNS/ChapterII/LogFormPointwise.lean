module

public import ANNS.ChapterII.LogFormDerivative
public import ANNS.ChapterII.LogFormGluing

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Local logarithms yield the global negative logarithmic differential. -/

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

open SmoothExponentialSequence ANNS.AlgebraicTopology
variable (b : A (scalars E M) U 0)

open ANNS.LineClass
variable (F : M → ℂ)

/-- The normalization uses the Čech convention of II.3.84. -/
def IsDLog (ξ : ManifoldExteriorDerivative.Section (E := E) (M := M) 1) : Prop :=
  ∀ (x : M) (v : Fin 1 → TangentSpace 𝓘(ℝ,E) x),
    ξ x v = -((show ℂ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℂ) F x (v 0)) / (period * F x))

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem IsDLog.unique {ξ η : ManifoldExteriorDerivative.Section (E := E) (M := M) 1}
    (h : IsDLog E F ξ) (h' : IsDLog E F η) : ξ = η := by
  funext x
  exact ContinuousAlternatingMap.ext fun v ↦ (h x v).trans (h' x v).symm

omit [T2Space M] in
theorem pointwise (h : Branches E U b F) (hu : iSup U = ⊤) (a : ScalarForm E U)
    (hf : deriv E U (negLogs E U b) = NativeCechForms.augmentation A₀ U 1 a.val) :
    IsDLog E F (toScalarSection c₀ hc₀ a.val.val) := by
  intro x v
  obtain ⟨i,hi⟩ := covers hu x
  let t : Fin 1 → κ := fun _ ↦ i
  have hx : x ∈ intersection U t := fun _ ↦ hi
  have he : NativeOpenFlat.d c₀ hc₀ A₀ (intersection U t) 0 (negLogs E U b t) =
      NativeCechForms.augmentation A₀ U 1 a.val t := congrFun hf t
  let g : M → ℂ := fun y ↦ -ev b t y
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g (intersection U t) :=
    fun y hy ↦ (ev_smooth b t hy).neg.contMDiffWithinAt
  have hz (y : M) (hy : y ∉ intersection U t) : g y = 0 :=
    (congrArg Neg.neg (show ev b t y = 0 from dite_eq_right hy)).trans neg_zero
  have eq : (NativeOpenFlat.d c₀ hc₀ A₀ (intersection U t) 0 (negLogs E U b t)).val x =
      a.val.val x := (congrArg (fun z ↦ z.val x) he).trans (augmentation_apply A₀ U 1 a.val t hx)
  have h₁ : differentialZero E (intersection U t) g hg hz x v =
      toScalarSection c₀ hc₀ a.val.val x v :=
    congrArg (fun w ↦ ScalarPrimalForms.formEquiv E (Fin 1) w v) eq
  rw [← h₁,differentialZero_apply E _ g hg hz x hx]
  exact logarithmic E F g x ((ev_smooth b t hx).neg.mdifferentiableAt (by simp))
    (neg_exp_eq E U b F h i x hi) (v 0)

end ANNS.ChapterII.Primitive.LogForm
