module

public import ANNS.ChapterII.LogFormFunctions
public import ANNS.ChapterII.SmoothExponential

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. Use the prescribed logarithms as negative local primitives. -/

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

def negLogs : Functions E U := by
  intro t
  refine localZero E (intersection U t) (fun x ↦ -ev b t x) ?_ ?_
  · exact fun x hx ↦ (ev_smooth b t hx).neg.contMDiffWithinAt
  · intro x hx
    exact congrArg Neg.neg (show ev b t x = 0 from dite_eq_right hx) |>.trans neg_zero

omit [T2Space M] in
theorem negLogs_value (i : κ) (x : M) :
    value E U (negLogs E U b) i x = -ev b (fun _ ↦ i) x := rfl

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
theorem cast_jump (a : A (GX M ℤ) U 1) (he : cm U (incl E M) 1 a = d (scalars E M) U 0 b)
    (t : Fin 2 → κ) (x : OrderedCech.meet U t) :
    ((a t).val x : ℂ) = ev b (fun _ ↦ t 1) x.val - ev b (fun _ ↦ t 0) x.val := by
  have h := ev_diff b t x.val x.property
  rw [← he,ev_of_mem _ _ x.property,Fin.sum_univ_two] at h
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul] at h
  have h0 : t ∘ (0 : Fin 2).succAbove = (fun _ : Fin 1 ↦ t 1) := by ext k; fin_cases k; rfl
  have h1 : t ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 ↦ t 0) := by ext k; fin_cases k; rfl
  rw [h0,h1] at h
  exact h.trans (sub_eq_add_neg _ _).symm

omit [T2Space M] in
theorem complex_jump (a : A (GX M ℤ) U 1) (he : cm U (incl E M) 1 a = d (scalars E M) U 0 b)
    (t : Fin 2 → κ) (x : OrderedCech.meet U t) :
    (cm U (coefficient M (fromInteger ℂ 1)) 1 a t).val x =
      value E U (negLogs E U b) (t 0) x.val - value E U (negLogs E U b) (t 1) x.val := by
  change (a t).val x • (1 : ℂ) = _
  rw [zsmul_eq_mul,mul_one,cast_jump E U b a he,negLogs_value,negLogs_value]
  abel

end ANNS.ChapterII.Primitive.LogForm
