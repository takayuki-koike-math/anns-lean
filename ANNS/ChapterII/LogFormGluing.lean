module

public import ANNS.ChapterII.PrimitiveSmooth

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. The signed Čech difference on an intersection. -/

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

omit [T2Space M] in
theorem negative_pair (f : Functions E U) (t : Fin 2 → κ) {x : M} (hx : x ∈ intersection U t) :
    ((-coboundary A₀ U 0 0 f) t).val x =
      (f (fun _ ↦ t 0)).val x - (f (fun _ ↦ t 1)).val x := by
  have h0 : t ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 ↦ t 1) := by ext k; fin_cases k; rfl
  have h1 : t ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 ↦ t 0) := by ext k; fin_cases k; rfl
  change -(coboundary A₀ U 0 0 f t).val x = _
  rw [coboundary_apply_at A₀ U 0 0 f t hx,Fin.sum_univ_two]
  rw [congrArg (fun s : Fin 1 → κ ↦ (f s).val x) h0,
    congrArg (fun s : Fin 1 → κ ↦ (f s).val x) h1]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul]
  abel

end ANNS.ChapterII.Primitive.LogForm
