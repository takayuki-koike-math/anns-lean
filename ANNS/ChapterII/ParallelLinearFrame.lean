module

public import ANNS.ChapterII.ParallelLinearValues

/-! # ANNS II.3.65, II.3.73, II.3.83. Realization of a constant vector in any chosen parallel frame. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.LinearPull

open FunctionRegularity SheafModules BundleConnection.Primal OrderedCech
open Filter Topology
open scoped ContDiff Manifold

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] {c : CousinData.Cocycle J M B} (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

theorem realize_at {U : Opens M} [ContractibleSpace U] {x : M} (hx : x ∈ U)
    (i : J) (hi : x ∈ c.U i) (v : Fin r → ℂ) :
    ∃ z : Parallel.sectionGroup c hc A U,
      value hc A U x z = c.transition (c.cover x).choose i x • v ∧
        ∀ᶠ w in 𝓝 x, value hc A U w z = c.transition (c.cover w).choose i w • v := by
  let z := (valueEquiv hc A hx).symm (c.transition (c.cover x).choose i x • v)
  have h : value hc A U x z = c.transition (c.cover x).choose i x • v :=
    (valueEquiv hc A hx).apply_symm_apply _
  refine ⟨z,h,?_⟩
  filter_upwards [locally_constant hc A z i hx hi,(c.isOpen_U i).eventually_mem hi] with w he hw
  rw [h,c.transition_inverse i _ hi (c.cover x).choose_spec,smul_inv_smul] at he
  rw [c.transition_inverse i _ hw (c.cover w).choose_spec,← he,inv_smul_smul]

omit [T2Space M] [SigmaCompactSpace M] in
theorem value_ext {U : Opens M} {a b : Parallel.sectionGroup c hc A U}
    (h : ∀ x ∈ U, value hc A U x a = value hc A U x b) : a = b := by
  apply Subtype.ext
  apply Open.ext A
  intro x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Subsingleton.elim v Fin.elim0]
  exact h x hx

end ANNS.ChapterII.LocalDeRham.LinearPull
