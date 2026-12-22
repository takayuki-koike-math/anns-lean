module

public import ANNSUedaBridge.GermChange

/-! # ANNS IV.6.8. Induced maps in degree one and the difference of two cocycles. -/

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
variable {P : Coeff E} {U : I → Opens Y} {V : J → Opens Y}
    (c : Cycle P U)

variable (Q : Coeff B) (f : ∀ p,E p →+ B p)
    (hf : ∀ {W : Opens Y} {a : (p : W) → E p.val}, P.pred a →
      Q.pred (fun p => f p.val (a p)))

include hf in
def transform : Cycle Q U where
  total := c.total
  val i j p hi hj := f p (c.val i j p hi hj)
  regular i j := hf (c.regular i j)
  add i j k p hi hj hk := by rw [← map_add,c.add]

theorem transformed :
    (c.transform Q f hf).cohomology = Sheaf.H.map (P.map Q f hf) 1 c.cohomology :=
  (c.natural _ f hf (fun _ _ _ _ _ => rfl)).symm

theorem subtraction (a b : Cycle P U) (h : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j),
    c.val i j p hi hj = a.val i j p hi hj - b.val i j p hi hj) :
    c.cohomology = a.cohomology - b.cohomology := by
  unfold cohomology
  rw [← map_sub,← cl_sub]
  apply congrArg (kappa P.sheaf 1 c.total)
  apply cl_eq_mk
  funext t
  apply Subtype.ext
  funext p
  exact h (t 0) (t 1) p.val (p.property 0) (p.property 1)

end Cycle

end
end ANNS.ChapterIV.GermCohomology
