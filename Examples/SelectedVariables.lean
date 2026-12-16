import ANNS.ChapterIII.SelectedVariables

open ANNS.ChapterIII.Hardy Set Metric
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} [CompactSpace ↥(closure U)] {r : ℝ} {hr : 0 < r}

-- The boundary value picture determines the analytic function and conversely.
example (hU : IsOpen U) (x y : X (closure U) (Fin 2) hr)
    (h : EqOn (function x) (function y) (U ×ˢ ball 0 r)) : x = y :=
  (remark_1_27 hU).2 x y h

-- The one-dimensional case uses a linear isometry from ℂ.
example (u : ℂ) : ‖line u‖ = ‖u‖ := line.norm_map _

example (x : X (closure U) Unit hr) :
    ‖QX 3 x‖ ≤ (r^3)⁻¹ * ‖x‖ := formula_119 3 x

example (x : X (closure U) Unit hr) :
    QX 1 (MX 1 x) = x := (decomposition_X 1 x).2

-- At N = 0 no coefficient is retained.
example (hU : IsOpen U) (x : X (closure U) Unit hr) :
    PX 0 x = 0 := by
  apply (remark_1_27 hU).2
  intro p hp
  rw [function_PX _ _ hU subset_closure hp,partialSum,Finset.range_zero,Finset.sum_empty]
  exact (map_zero (extendFunctional (ev (closure U) Unit hr p))).symm

example (hU : IsOpen U) (n : ℕ) (x : X (closure U) Unit hr)
    {p : E × W Unit} (hp : p ∈ U ×ˢ ball 0 r) :
    function (QX n x) p = tail (function x) n p := function_QX n x hU subset_closure hp

-- A multiplier bounded by 1 acts by a contraction in the weak sense.
example (b : E × W (Fin 3) → ℂ) (hb : RegularOn (closure U) r b)
    (h : ∀ p ∈ U ×ˢ ball 0 r, ‖b p‖ ≤ 1) (x : X (closure U) (Fin 3) hr) :
    ‖(multiply hr hb).completion x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using formula_118 hb zero_le_one h x
