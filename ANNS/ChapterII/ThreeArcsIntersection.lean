module

public import ANNS.ChapterII.ThreeArcsCover

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. The three connected overlaps and the missing two-simplex. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext

theorem overlap {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) (w : d < a + 100) :
    arc a b ⊓ arc c d = arc c b := by
  ext z
  constructor
  · rintro ⟨⟨x,⟨hx,hx'⟩,rfl⟩,⟨y,⟨hy,hy'⟩,he⟩⟩
    obtain rfl : y = x := short w (by linarith) hy' hx (by linarith) he
    exact ⟨y,⟨hy,hx'⟩,rfl⟩
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,⟨by linarith,hx'⟩,rfl⟩,⟨x,⟨hx,by linarith⟩,rfl⟩⟩

theorem first : V 0 ⊓ V 1 = arc 24 26 :=
  overlap (a := -10) (d := 51) (by norm_num) (by norm_num) (by norm_num)

theorem second : V 1 ⊓ V 2 = arc 49 51 :=
  overlap (a := 24) (d := 110) (by norm_num) (by norm_num) (by norm_num)

theorem last_arc : V 2 = arc (-51) 10 := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨x-1,⟨by linarith,by linarith⟩,(circleCover_eq_iff _ _).mpr ⟨-1,by norm_num; ring⟩⟩
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨x+1,⟨by linarith,by linarith⟩,(circleCover_eq_iff _ _).mpr ⟨1,by norm_num⟩⟩

theorem third : V 2 ⊓ V 0 = arc (-10) 10 := by
  rw [last_arc]
  exact overlap (a := -51) (d := 26) (by norm_num) (by norm_num) (by norm_num)

theorem no_triple {z : X} (ha : z ∈ V 0) (hb : z ∈ V 1) (hc : z ∈ V 2) : False := by
  have h : z ∈ V 0 ⊓ V 1 := ⟨ha,hb⟩
  rw [first] at h
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := h
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := hc
  have e := short (a := 24) (b := 110) (by norm_num) hx (by linarith)
    (by linarith) hy' he.symm
  linarith

theorem patch (i : Fin 3) : ContractibleSpace (V i) := by
  fin_cases i
  · exact contractible (-10) 26 (by norm_num) (by norm_num)
  · exact contractible 24 51 (by norm_num) (by norm_num)
  · exact contractible 49 110 (by norm_num) (by norm_num)

theorem pair (i j : Fin 3) : ContractibleSpace ↥(V i ⊓ V j : Opens X) := by
  have h₁ : ContractibleSpace ↥(V 0 ⊓ V 1 : Opens X) := by
    rw [first]
    exact contractible 24 26 (by norm_num) (by norm_num)
  have h₂ : ContractibleSpace ↥(V 1 ⊓ V 2 : Opens X) := by
    rw [second]
    exact contractible 49 51 (by norm_num) (by norm_num)
  have h₃ : ContractibleSpace ↥(V 2 ⊓ V 0 : Opens X) := by
    rw [third]
    exact contractible (-10) 10 (by norm_num) (by norm_num)
  fin_cases i <;> fin_cases j <;> first
  | exact h₁
  | exact h₂
  | exact h₃
  | rw [inf_idem]; exact patch _
  | rw [inf_comm]; first | exact h₁ | exact h₂ | exact h₃

end ANNS.ChapterII.OrderedCech.ThreeArcs
