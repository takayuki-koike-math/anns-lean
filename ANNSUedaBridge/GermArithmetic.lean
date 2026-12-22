module

public import ANNSUedaBridge.GermTransport

/-! # ANNS IV.6.9. Arithmetic of cohomology classes on common refinements. -/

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

theorem class_refine (e : Cycle P V) (r : Refinement (X := TopCat.of Y) U V)
    (h : ∀ i j p (hi : p ∈ V i) (hj : p ∈ V j),
      e.val i j p hi hj = c.val (r.index i) (r.index j) p (r.le i hi) (r.le j hj)) :
    e.cohomology = c.cohomology := by
  unfold cohomology
  rw [← kappa_refine r c.total e.total,cl_pull]
  exact congrArg (kappa P.sheaf 1 e.total) (cl_eq_mk _ _ _ _ (by
    funext t
    exact Subtype.ext (funext (fun p => h _ _ _ (p.property 0) (p.property 1)))))

def over {W : K → Opens Y} (hw : iSup W = ⊤) (r : Refinement (X := TopCat.of Y) U W) :
    Cycle P W where
  total := hw
  val i j p hi hj := c.val (r.index i) (r.index j) p (r.le i hi) (r.le j hj)
  regular i j := P.res (homOfLE (inf_le_inf (r.le i) (r.le j))) _
    (c.regular (r.index i) (r.index j))
  add _ _ _ _ _ _ _ := c.add _ _ _ _ _ _ _

theorem over_class {W : K → Opens Y} (hw : iSup W = ⊤)
    (r : Refinement (X := TopCat.of Y) U W) : (c.over hw r).cohomology = c.cohomology :=
  c.class_refine _ r (fun _ _ _ _ _ => rfl)

def plus (e : Cycle P U) : Cycle P U where
  total := c.total
  val i j p hi hj := c.val i j p hi hj + e.val i j p hi hj
  regular i j := P.add_mem (c.regular i j) (e.regular i j)
  add i j k p hi hj hk := by rw [add_add_add_comm,c.add _ _ _ _ hi hj hk,e.add _ _ _ _ hi hj hk]

theorem plus_class (e : Cycle P U) :
    (c.plus e).cohomology = c.cohomology + e.cohomology := by
  unfold cohomology
  rw [← map_add,← cl_add]
  exact congrArg (kappa P.sheaf 1 c.total) (cl_eq_mk _ _ _ _ rfl)

theorem class_sum (e : Cycle P V) {W : K → Opens Y} (g : Cycle P W)
    (r : Refinement (X := TopCat.of Y) U W) (s : Refinement (X := TopCat.of Y) V W)
    (h : ∀ i j p (hi : p ∈ W i) (hj : p ∈ W j), g.val i j p hi hj =
      c.val (r.index i) (r.index j) p (r.le i hi) (r.le j hj) +
      e.val (s.index i) (s.index j) p (s.le i hi) (s.le j hj)) :
    g.cohomology = c.cohomology + e.cohomology := by
  rw [← c.over_class g.total r,← e.over_class g.total s,← plus_class]
  exact class_refine _ _ ⟨id,fun _ => le_rfl⟩ h

end Cycle

end
end ANNS.ChapterIV.GermCohomology
