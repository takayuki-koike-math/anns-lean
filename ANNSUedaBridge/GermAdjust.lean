module

public import ANNSUedaBridge.GermFrames
public import ANNSUedaBridge.GermSubsheaf

/-! # ANNS IV.6.10. Changing frames and viewing a cocycle in a subsheaf. -/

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

variable (b : ∀ i,P.group (U i))

def adjust : Cycle P U where
  total := c.total
  val i j p hi hj := c.val i j p hi hj + (b j).val ⟨p,hj⟩ - (b i).val ⟨p,hi⟩
  regular i j := by
    have h1 := P.res (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)) _ (b i).property
    have h2 := P.res (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)) _ (b j).property
    simp only [sub_eq_add_neg]
    exact P.add_mem (P.add_mem (c.regular i j) h2) (P.neg_mem h1)
  add i j k p hi hj hk := by
    rw [← c.add i j k p hi hj hk]
    abel

theorem adjust_class : (c.adjust b).cohomology = c.cohomology := by
  apply ((c.adjust b).eq_iff c c.total ⟨id,fun _ => le_rfl⟩ ⟨id,fun _ => le_rfl⟩).mpr
  refine ⟨b,fun i j p hi hj => ?_⟩
  change c.val i j p hi hj + (b j).val ⟨p,hj⟩ - (b i).val ⟨p,hi⟩ - c.val i j p hi hj = _
  abel

def direct : Refinement (X := TopCat.of Y) U U := ⟨id,fun _ => le_rfl⟩

theorem class_eq (e : Cycle P U) (h : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j),
    c.val i j p hi hj = e.val i j p hi hj) : c.cohomology = e.cohomology :=
  e.class_refine _ direct h

def narrow (D : ∀ p,AddSubgroup (E p))
    (h : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j), c.val i j p hi hj ∈ D p) :
    Cycle (P.cut D) U where
  total := c.total
  val := c.val
  regular i j := ⟨c.regular i j,fun p => h _ _ _ p.property.1 p.property.2⟩
  add := c.add

end Cycle

namespace Coeff
variable (P : Coeff E) (D : ∀ p,AddSubgroup (E p))

def forget : (P.cut D).HOne →+ P.HOne :=
  (P.cut D).induce P (fun _ => AddMonoidHom.id _) (fun h => h.1)

end Coeff

end
end ANNS.ChapterIV.GermCohomology
