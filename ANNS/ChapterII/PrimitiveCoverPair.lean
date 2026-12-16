module

public import ANNS.ChapterII.PrimitiveCoverEntry

/-! # ANNS II.3.83–84. Representatives on arbitrary intersections and prescribed primitives. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.Cover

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

open LocalDeRham ScalarDescent OrderedCech.Parallel
attribute [local instance] ANNS.ChapterII.sections_additive

variable (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0)

theorem jump_iff (f : Functions E U) :
    (cycle E U 1 z hz).val.val = -coboundary A₀ U 0 0 f ↔
      ∀ (t : Fin 2 → κ) (x : OrderedCech.meet U t),
        (z t).val x = value E U f (t 0) x.val - value E U f (t 1) x.val := by
  constructor
  · intro h t x
    rw [← cycle_value E U 1 z hz,h,LogForm.negative_pair E U f t x.property]
    rfl
  · intro hf
    funext t
    apply Open.ext A₀
    intro x hx
    rw [LogForm.negative_pair E U f t hx]
    apply ContinuousAlternatingMap.ext
    intro u
    rw [show u = (fun k : Fin 0 ↦ k.elim0) from Subsingleton.elim _ _]
    change (_ : Fin 1 → ℂ) = _
    funext k
    fin_cases k
    exact (cycle_value E U 1 z hz t ⟨x,hx⟩).trans (hf t ⟨x,hx⟩)

include hz in
theorem prescribed (f : Functions E U)
    (hf : ∀ (t : Fin 2 → κ) (x : OrderedCech.meet U t),
      (z t).val x = value E U f (t 0) x.val - value E U f (t 1) x.val) :
    ∃! a : ScalarForm E U, Represents E U a z f := by
  obtain ⟨a,ha,h⟩ := glue_unique c₀ hc₀ A₀ U (cycle E U 1 z hz) f ((jump_iff E U z hz f).mpr hf)
  exact ⟨a,⟨ha,hf⟩,fun u hu ↦ h u hu.1⟩

theorem represents_glued :
    Represents E U (glued c₀ hc₀ A₀ U (cycle E U 1 z hz)) z
      (weighted c₀ hc₀ A₀ U (cycle E U 1 z hz)) :=
  ⟨weighted_d _ _ _ _ _,(jump_iff E U z hz _).mp (weighted_delta _ _ _ _ _)⟩

open Set in
theorem weighted_glued :
    IsWeighted E U z (weighted c₀ hc₀ A₀ U (cycle E U 1 z hz)) := by
  intro j x hj
  unfold value
  rw [weighted_formula c₀ hc₀ A₀ U _ j hj x.property,
    ContinuousAlternatingMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hxi : x.val ∈ U i := partition_subordinate (E := E) U i
    (subset_tsupport _ (((partition (E := E) U).mem_finsupport x).mp hi))
  have hx : x.val ∈ OrderedCech.meet U ![j,i] := by intro k; fin_cases k <;> assumption
  rw [zeroExtend,dite_eq_left hx,ContinuousAlternatingMap.smul_apply]
  exact congrArg (fun y : ℂ ↦ (partition (E := E) U) i x • y)
    (cycle_value E U 1 z hz ![j,i] ⟨x.val,hx⟩)

end ANNS.ChapterII.Primitive.Cover
