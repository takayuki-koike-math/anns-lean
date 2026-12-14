module

public import ANNS.ChapterI.UnboundedOperators
public import ANNS.ChapterI.TVSSubspaces
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # ANNS Mini-Exercise I.6.16(iii): a closed unbounded operator

The exercise asks for an example. Appendix pp. 824–825 uses differentiation on
compactly supported smooth functions in `L²(ℝ)`. We instead give the diagonal
operator `xₙ ↦ n xₙ` on its maximal domain in complex `ℓ²`. Its graph is closed,
its domain contains every finitely supported sequence, and its values on unit
vectors rule out a continuous extension to the whole Hilbert space.
-/

@[expose] public section

open Set Topology Filter

namespace ANNS.Operator

/-- The graph of multiplication by the coordinate index on complex `ℓ²`. -/
def diagonalGraph : Submodule ℂ (TVS.SequenceSpace × TVS.SequenceSpace) where
  carrier := {p | ∀ n : ℕ, p.2 n = (n : ℂ) * p.1 n}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq n
    change p.2 n + q.2 n = (n : ℂ) * (p.1 n + q.1 n)
    rw [hp n, hq n, mul_add]
  smul_mem' := by
    intro a p hp n
    change a * p.2 n = (n : ℂ) * (a * p.1 n)
    rw [hp n]
    ring

/-- The graph has no nonzero vector above zero, so it defines an operator. -/
theorem diagonalGraph_zero_fiber :
    ∀ p ∈ diagonalGraph, p.1 = 0 → p.2 = 0 := by
  intro p hp hzero
  apply lp.ext
  funext n
  simpa [hzero] using hp n

/-- Multiplication by `n`, defined precisely when its values are square summable. -/
noncomputable def diagonal : Map TVS.SequenceSpace TVS.SequenceSpace :=
  diagonalGraph.toLinearPMap

theorem diagonal_graph : diagonal.graph = diagonalGraph :=
  diagonalGraph.toLinearPMap_graph_eq diagonalGraph_zero_fiber

/-- Coordinate evaluation makes the graph an intersection of closed linear equations. -/
theorem diagonal_closed : diagonal.IsClosed := by
  rw [LinearPMap.IsClosed, diagonal_graph]
  change IsClosed {p : TVS.SequenceSpace × TVS.SequenceSpace |
    ∀ n : ℕ, p.2 n = (n : ℂ) * p.1 n}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  exact isClosed_eq ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.comp continuous_snd)
    (continuous_const.mul ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n).continuous.comp continuous_fst))

theorem single_mem_diagonalGraph (k : ℕ) (z : ℂ) :
    (lp.single 2 k z, lp.single 2 k ((k : ℂ) * z)) ∈ diagonalGraph := by
  intro n
  by_cases hn : n = k
  · subst n
    simp
  · simp [lp.single_apply, hn]

theorem single_mem_diagonal_domain (k : ℕ) (z : ℂ) :
    lp.single 2 k z ∈ diagonal.domain := by
  apply diagonal.mem_domain_of_mem_graph
  rw [diagonal_graph]
  exact single_mem_diagonalGraph k z

/-- Finite-support approximations prove that the domain is dense in `ℓ²`. -/
theorem diagonal_dense : Dense (diagonal.domain : Set TVS.SequenceSpace) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
  exact Eventually.of_forall fun s ↦
    diagonal.domain.sum_mem fun n _ ↦ single_mem_diagonal_domain n (x n)

theorem diagonal_single (k : ℕ) (z : ℂ) :
    diagonal ⟨lp.single 2 k z, single_mem_diagonal_domain k z⟩ =
      lp.single 2 k ((k : ℂ) * z) := by
  have h := single_mem_diagonalGraph k z
  rw [← diagonal_graph] at h
  exact diagonal.mem_graph_snd_inj (diagonal.mem_graph _) h rfl

/-- Unit vectors have images of arbitrarily large norm, so no full continuous extension exists. -/
theorem diagonal_no_continuous_extension :
    ¬ ∃ F : TVS.SequenceSpace →L[ℂ] TVS.SequenceSpace,
      ∀ x : diagonal.domain, F x.val = diagonal x := by
  rintro ⟨F, hF⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖F‖
  let e : diagonal.domain := ⟨lp.single 2 k 1, single_mem_diagonal_domain k 1⟩
  have h := F.le_opNorm e.val
  rw [hF e] at h
  change ‖diagonal ⟨lp.single 2 k 1, _⟩‖ ≤
    ‖F‖ * ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1‖ at h
  rw [diagonal_single, mul_one,
    lp.norm_single (by norm_num : (0 : ENNReal) < 2),
    lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one, mul_one,
    Complex.norm_natCast] at h
  exact (not_le_of_gt hk) h

end ANNS.Operator

namespace ANNS.ChapterI

/-- I.6.16(iii): a densely defined, closable operator on a Hilbert space with no full
continuous extension. The supplied diagonal example is even closed. -/
theorem mini_6_16_iii :
    ∃ T : Operator.Map TVS.SequenceSpace TVS.SequenceSpace,
      Dense (T.domain : Set TVS.SequenceSpace) ∧ T.IsClosed ∧ T.IsClosable ∧
      ¬ ∃ F : TVS.SequenceSpace →L[ℂ] TVS.SequenceSpace, ∀ x : T.domain, F x.val = T x :=
  ⟨Operator.diagonal, Operator.diagonal_dense, Operator.diagonal_closed,
    Operator.diagonal_closed.isClosable, Operator.diagonal_no_continuous_extension⟩

end ANNS.ChapterI
