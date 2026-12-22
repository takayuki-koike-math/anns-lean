module

public import ANNSUedaBridge.GermTransform
public import ANNS.ChapterII.CechComparisonLimit

/-! # ANNS IV.6.8. Representatives of all first cohomology classes. -/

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

namespace Coeff
variable (P : Coeff E) (Q : Coeff B)
    (f : ∀ p,E p →+ B p)
    (hf : ∀ {W : Opens Y} {a : (p : W) → E p.val}, P.pred a →
      Q.pred (fun p => f p.val (a p)))

include hf in
def induce : P.HOne →+ Q.HOne :=
  Sheaf.H.map (P.map Q f hf) 1

end Coeff

namespace Cycle
variable {P : Coeff E} {Q : Coeff B} {U : I → Opens Y} {V : J → Opens Y}
    (c : Cycle P U)

theorem induce (e : Cycle Q U) (f : ∀ p,E p →+ B p)
    (hf : ∀ {W : Opens Y} {a : (p : W) → E p.val}, P.pred a →
      Q.pred (fun p => f p.val (a p)))
    (h : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j), f p (c.val i j p hi hj) = e.val i j p hi hj) :
    P.induce Q f hf c.cohomology = e.cohomology := c.natural _ f hf h

theorem class_rep (x : P.HOne) :
    ∃ (T : Type) (U : T → Opens Y) (a : A P.sheaf U 1) (h : d P.sheaf U 1 a = 0)
      (ht : iSup U = ⊤), kappa P.sheaf 1 ht (cl a h) = x := by
  have := global_degree_one_iso P.sheaf
  obtain ⟨z,hz⟩ := (AddCommGrpCat.epi_iff_surjective (globalMap P.sheaf 1)).mp
    inferInstance x
  obtain ⟨D,b,rfl⟩ := global_rep P.sheaf 1 z
  obtain ⟨a,ha,rfl⟩ := cl_surj b
  exact ⟨_,D.family,a,ha,D.total,(global_apply P.sheaf 1 D.total _).symm.trans hz⟩

end Cycle

end
end ANNS.ChapterIV.GermCohomology
