module

public import ANNSUedaBridge.SemipositiveExterior

/-! # ANNS V.2.1. Global weights include the canonical section as a frame on the complement. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
variable {φ θ : J → X → ℝ} {i j : J}

namespace Divisor
variable (D : Divisor E Z J)

def complete (hz : IsClosed Z) : Divisor E Z (Option J) where
  patch := D.domain
  op i := by cases i; exact hz.isOpen_compl; exact D.op _
  cover _ hx := by
    obtain ⟨i,h⟩ := mem_iUnion.mp (D.cover hx)
    exact mem_iUnion.mpr ⟨some i,h⟩
  thin := D.thin
  eqn := D.equation
  hol i := by cases i; exact contMDiffOn_const; exact D.hol _
  vanishes i x h := by
    cases i
    · exact iff_of_false one_ne_zero h
    exact D.vanishes _ x h
  unit := D.scalar
  hol_unit := D.scalar_hol
  nonzero := D.scalar_ne
  law := D.scalar_law
  relation := D.scalar_relation

theorem full (hz : IsClosed Z) : (D.complete hz).charts = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x ∈ Z
  · exact (D.complete hz).cover h
  exact mem_iUnion.mpr ⟨none,h⟩

end Divisor

def join (φ : J → X → ℝ) (u : X → ℝ) : Option J → X → ℝ
  | none => u
  | some i => φ i

theorem logSq_inv (t : ℂ) : logSq t⁻¹ = -logSq t := by
  simp only [logSq,norm_inv,Real.log_inv]
  ring

theorem join_iff (hz : IsClosed Z) :
    Weights (D.complete hz) univ (join φ u) ↔
      Weights D univ φ ∧ Potential E Zᶜ u ∧
      ∀ i x, x ∈ D.patch i → x ∉ Z → φ i x = u x + logSq (D.eqn i x) := by
  constructor
  · intro h
    refine ⟨⟨fun i => h.potential (some i),
      fun i j => h.law (some i) (some j)⟩,?_,fun i x hi hx =>
        h.law (some i) none x hi hx trivial⟩
    exact (h.potential none).mono (fun _ hx => ⟨hx,trivial⟩)
  rintro ⟨hf,hv,he⟩
  constructor
  · rintro (_|i)
    · exact hv.mono inter_subset_left
    exact hf.potential i
  rintro (_|i) (_|j) x hi hj hx
  · change u x = u x + logSq 1
    simp [logSq]
  · change u x = φ j x + logSq (D.eqn j x)⁻¹
    rw [he _ _ hj hi,logSq_inv]
    ring
  · exact he i x hi hj
  exact hf.law i j _ hi hj hx

end
end ANNS.ChapterV.DiscWeights
