module

public import ANNS.ChapterIII.SignedBoundaryGraph

/-! # ANNS III.2.148. Local normal coordinates with both the boundary and side equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}

structure Chart (Ω : Opens (H (m+1))) (ρ : H (m+1) → ℝ) (x : H (m+1))
    (r : Fin m → ℝ) where
  phi : OpenPartialHomeomorph (H (m+1)) (H (m+1))
  rem : Base m → ℝ
  normal : ∃ U τ b, NormalForm (frontier (Ω : Set (H (m+1)))) ρ x r U τ b phi rem
  side : ∀ᶠ w in 𝓝 0, phi w ∈ Ω ↔ graphHeight r rem (base m w) < height m w

theorem chart_exists (a : Side Ω ρ x) (e : IsEigenlist ρ x r) :
    Nonempty (Chart Ω ρ x r) := by
  obtain ⟨A⟩ := adapted_exists a.smooth e
  obtain ⟨Φ,hΦ,hs,hx,hf,hg⟩ := A.chart_inverse
  obtain ⟨R,j⟩ := A.formula_103 a.defines
  refine ⟨⟨Φ,R,?_,?_⟩⟩
  · refine ⟨A.U,A.τ,fun i => Matrix.of fun j k => (1/2:ℂ) *
      A.B (ANNS.ChapterIII.OneOne.e j) (ANNS.ChapterIII.OneOne.e k) i,
      A.pos,?_,hs,hx,hf,hg,?_,?_,?_⟩
    · intro w i
      rw [hΦ]
      exact A.chart_coordinates w i
    · exact fun w hw => ((hf w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    · exact fun w hw => ((hg w hw).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
    · rw [hΦ]
      exact j
  · rw [hΦ]
    exact signed_graph a j

namespace Chart

variable (a : Chart Ω ρ x r)

theorem center : a.phi 0 = x := by
  obtain ⟨_,_,_,h⟩ := a.normal
  exact h.center

theorem source : 0 ∈ a.phi.source := by
  obtain ⟨_,_,_,h⟩ := a.normal
  exact h.source

theorem hol : AnalyticOnNhd ℂ a.phi a.phi.source := by
  obtain ⟨_,_,_,h⟩ := a.normal
  exact h.holomorphic

theorem inverse : AnalyticOnNhd ℂ a.phi.symm a.phi.target := by
  obtain ⟨_,_,_,h⟩ := a.normal
  exact h.inverse

theorem expansion :
    Formula103 (frontier (Ω : Set (H (m+1)))) ρ x r a.phi a.rem := by
  obtain ⟨_,_,_,h⟩ := a.normal
  exact h.equation

theorem target : x ∈ a.phi.target := (congrArg (fun t => t ∈ a.phi.target) a.center).mp (a.phi.map_source a.source)

theorem origin : a.phi.symm x = 0 := by
  exact (congrArg a.phi.symm a.center.symm).trans (a.phi.left_inv a.source)

theorem on_closure : ∀ᶠ w in 𝓝 0, a.phi w ∈ closure (Ω : Set (H (m+1))) ↔
    graphHeight r a.rem (base m w) ≤ height m w := by
  filter_upwards [a.side,a.expansion.graph] with w h k
  rw [Ω.isOpen.frontier_eq] at k
  change a.phi w ∈ closure (Ω : Set (H (m+1))) \ (Ω : Set (H (m+1))) ↔
    height m w = graphHeight r a.rem (base m w) at k
  constructor
  · intro e
    by_cases b : a.phi w ∈ Ω
    · exact (h.mp b).le
    · exact (k.mp ⟨e,b⟩).symm.le
  · intro e
    rcases e.eq_or_lt with q|q
    · exact (k.mpr q.symm).1
    · exact subset_closure (h.mpr q)

end Chart

end ANNS.ChapterIII.Cartan.Boundary.Supporting

