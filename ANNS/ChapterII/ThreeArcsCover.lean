module

public import ANNS.ChapterII.SingularOneSmall
public import ANNS.ChapterII.RefinementNotSurjective
public import ANNS.ChapterI.TorusLattice

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. The exact three intervals in the solution, in turns divided by 100. -/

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

abbrev X := TopCat.of Circle

def arc (a b : ℝ) : Opens X :=
  ⟨circleCover '' Set.Ioo (a / 100) (b / 100),
    circleCover_covering.isOpenMap _ isOpen_Ioo⟩

theorem short {a b : ℝ} (h : b < a + 100) {x y : ℝ}
    (hx : a / 100 < x) (hx' : x < b / 100) (hy : a / 100 < y) (hy' : y < b / 100)
    (e : circleCover x = circleCover y) : x = y := by
  obtain ⟨m,hm⟩ := (circleCover_eq_iff x y).mp e
  have hl : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
  have hr : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  rw [show m = 0 by omega,Int.cast_zero,add_zero] at hm
  exact hm

theorem contractible (a b : ℝ) (hl : a < b) (hr : b < a+100) :
    ContractibleSpace (arc a b) := by
  let D := Set.Ioo (a/100) (b/100)
  let f : D → Circle := circleCover ∘ Subtype.val
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      (circleCover_covering.continuous.comp continuous_subtypeVal) ?_
      (circleCover_covering.isOpenMap.comp isOpen_Ioo.isOpenMap_subtypeVal)
    exact fun x y h ↦ Subtype.ext (short hr x.property.1 x.property.2 y.property.1 y.property.2 h)
  have : ContractibleSpace D := (convex_Ioo _ _).contractibleSpace
    (Set.nonempty_Ioo.mpr (by linarith))
  have e : (arc a b : Set Circle) = Set.range f :=
    Set.ext fun _ ↦ ⟨fun ⟨x,hx,h⟩ ↦ ⟨⟨x,hx⟩,h⟩,fun ⟨x,h⟩ ↦ ⟨x,x.property,h⟩⟩
  change ContractibleSpace ↥(arc a b : Set Circle)
  rw [e]
  exact hf.isEmbedding.toHomeomorph.symm.contractibleSpace

def V : Fin 3 → Opens X := ![arc (-10) 26,arc 24 51,arc 49 110]

theorem total : iSup V = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := circleCover_surjective z
  have e := ((circleCover_eq_iff _ _).mpr ⟨⌊x⌋,(Int.fract_add_floor x).symm⟩).symm
  have h := Int.fract_nonneg x
  have h' := Int.fract_lt_one x
  apply Opens.mem_iSup.mpr
  by_cases h₁ : Int.fract x < 26 / 100
  · exact ⟨0,Int.fract x,⟨by linarith,h₁⟩,e⟩
  by_cases h₂ : Int.fract x < 51 / 100
  · exact ⟨1,Int.fract x,⟨by linarith,h₂⟩,e⟩
  exact ⟨2,Int.fract x,⟨by linarith,by linarith⟩,e⟩

end ANNS.ChapterII.OrderedCech.ThreeArcs
