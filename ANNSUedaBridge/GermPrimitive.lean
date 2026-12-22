module

public import ANNSUedaBridge.GermCycle

/-! # ANNS IV.6.8. The exact vanishing test on the original covering. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

namespace Cycle
variable {P : Coeff E} {Q : Coeff B} {U : I → Opens Y} {V : J → Opens Y}
    (c : Cycle P U)

def vertex (b : A P.sheaf U 0) (i : I) : P.group (U i) :=
  point P.sheaf.obj U b i le_rfl

theorem single (b : A P.sheaf U 0) (w : Fin 1 → I)
    (x : meet (X := TopCat.of Y) U w) :
    (b w).val x = (vertex b (w 0)).val ⟨x.val,x.property 0⟩ := by
  obtain ⟨i,rfl⟩ : ∃ i, w = fun _ => i := ⟨w 0, by funext r; fin_cases r; rfl⟩
  rfl

theorem delta (b : A P.sheaf U 0) (t : Fin 2 → I) (p : meet (X := TopCat.of Y) U t) :
    ((d P.sheaf U 0 b) t).val p =
      (vertex b (t 1)).val ⟨p.val,p.property 1⟩ - (vertex b (t 0)).val ⟨p.val,p.property 0⟩ := by
  unfold d
  rw [coboundary_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg]
  exact congrArg₂ (· + ·)
    (single b (t ∘ (0 : Fin 2).succAbove) ⟨p.val,fun l => p.property _⟩)
    (congrArg Neg.neg (single b (t ∘ (1 : Fin 2).succAbove) ⟨p.val,fun l => p.property _⟩))

def vertices (a : ∀ i, P.group (U i)) : A P.sheaf U 0 := fun t =>
  res P.sheaf.obj (show meet (X := TopCat.of Y) U t ≤ U (t 0) from fun _ h => h 0) (a (t 0))

/-- The zero class has a primitive on the original cover. -/
theorem zero_iff : c.cohomology = 0 ↔
    ∃ b : ∀ i,P.group (U i), ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j),
      c.val i j p hi hj = (b j).val ⟨p,hj⟩ - (b i).val ⟨p,hi⟩ := by
  rw [c.zero_iff_boundary]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨vertex b,fun i j p hi hj => ?_⟩
    have hp : p ∈ meet (X := TopCat.of Y) U ![i,j] := by
      intro a
      fin_cases a
      · exact hi
      · exact hj
    have e := delta b ![i,j] ⟨p,hp⟩
    rw [hb] at e
    exact e
  rintro ⟨b,hb⟩
  refine ⟨vertices b,?_⟩
  funext t
  apply Subtype.ext
  funext p
  exact (delta (vertices b) t p).trans
    (hb (t 0) (t 1) p.val (p.property 0) (p.property 1)).symm

end Cycle

end
end ANNS.ChapterIV.GermCohomology
