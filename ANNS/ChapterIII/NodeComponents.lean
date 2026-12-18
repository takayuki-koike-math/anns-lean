module

public import ANNS.ChapterIII.NodeBranchIdeals

/-! # ANNS III.2.39. The two axes are exactly the local branches of the coordinate cross at its singular point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace NodeBranches

open Node Branches

theorem cover : side 0 ∪ side 1 = Set.univ := by
  rw [side,side,← Set.preimage_union,← support]
  exact Set.eq_univ_of_forall fun p ↦ p.property

theorem line_cover : line 0 ⊔ line 1 = ⊤ := by
  rw [line,line,← set_union,cover]
  rfl

theorem not_irreducible : ¬ IrreducibleAt J.object origin := by
  intro h
  have e := h.2.2 _ _ (line_analytic 0) (line_analytic 1) line_cover.symm
  rcases e with e|e
  · exact one_ne_zero (line_le (i := 1) (j := 0) (le_top.trans_eq e))
  exact zero_ne_one (line_le (i := 0) (j := 1) (le_top.trans_eq e))

theorem not_global : ¬ GloballyIrreducible J.object := by
  intro h
  have s := h.2 _ _ (side_analytic 0) (side_analytic 1) cover
  have full (i : Fin 2) (e : side i = Set.univ) : line i = ⊤ := by rw [line,e]; rfl
  rcases s with e|e
  · exact one_ne_zero (line_le (i := 1) (j := 0) (le_top.trans_eq (full _ e).symm))
  exact zero_ne_one (line_le (i := 0) (j := 1) (le_top.trans_eq (full _ e).symm))

def axes : Finset (SetGerm J.object origin) := {line 0,line 1}

theorem mem_axes {P : SetGerm J.object origin} :
    P ∈ axes ↔ ∃ i, P = line i := by
  rw [axes,Finset.mem_insert,Finset.mem_singleton]
  refine ⟨fun e ↦ e.elim (fun h ↦ ⟨0,h⟩) (fun h ↦ ⟨1,h⟩),?_⟩
  rintro ⟨i,rfl⟩
  fin_cases i <;> simp

theorem exact_branches : components space (analytic_top space origin) = axes := by
  symm
  apply uniqueness
  · intro P hP
    obtain ⟨i,rfl⟩ := mem_axes.mp hP
    exact line_irreducible i
  · simp only [axes,Finset.sup_insert,Finset.sup_singleton,id_eq,line_cover]
  intro P hP Q hQ hle
  obtain ⟨i,rfl⟩ := mem_axes.mp hP
  obtain ⟨j,rfl⟩ := mem_axes.mp hQ
  rw [line_le hle]

theorem branches_card : (components space (analytic_top space origin)).card = 2 := by
  have hn : line 0 ≠ line 1 := fun h ↦ zero_ne_one (line_le h.le)
  rw [exact_branches,axes,Finset.card_pair hn]

end NodeBranches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
