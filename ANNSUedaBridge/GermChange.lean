module

public import ANNSUedaBridge.GermPrimitive

/-! # ANNS IV.6.8. Comparing two cocycles and changing coefficients. -/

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

/-- A common cover suffices for comparing the derived classes. -/
theorem eq_iff (e : Cycle P V) {W : K → Opens Y} (hw : iSup W = ⊤)
    (r : Refinement (X := TopCat.of Y) U W) (s : Refinement (X := TopCat.of Y) V W) :
    c.cohomology = e.cohomology ↔
    ∃ b : ∀ i,P.group (W i), ∀ i j p (hi : p ∈ W i) (hj : p ∈ W j),
      c.val (r.index i) (r.index j) p (r.le i hi) (r.le j hj) -
      e.val (s.index i) (s.index j) p (s.le i hi) (s.le j hj) =
        (b j).val ⟨p,hj⟩ - (b i).val ⟨p,hi⟩ := by
  unfold cohomology
  rw [← kappa_refine r c.total hw,← kappa_refine s e.total hw,
    (degree_one_inj P.sheaf hw).eq_iff,cl_pull,cl_pull,cl_change]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨vertex b,fun i j p hi hj => ?_⟩
    have hp : p ∈ meet (X := TopCat.of Y) W ![i,j] := by
      intro a
      fin_cases a
      · exact hi
      · exact hj
    have h := delta b ![i,j] ⟨p,hp⟩
    rw [hb] at h
    exact h
  rintro ⟨b,hb⟩
  refine ⟨vertices b,?_⟩
  funext t
  apply Subtype.ext
  funext p
  exact (delta (vertices b) t p).trans
    (hb (t 0) (t 1) p.val (p.property 0) (p.property 1)).symm

theorem natural (e : Cycle Q U) (f : ∀ p,E p →+ B p)
    (hf : ∀ {W : Opens Y} {a : (p : W) → E p.val}, P.pred a →
      Q.pred (fun p => f p.val (a p)))
    (h : ∀ i j p (hi : p ∈ U i) (hj : p ∈ U j), f p (c.val i j p hi hj) = e.val i j p hi hj) :
    Sheaf.H.map (P.map Q f hf) 1 c.cohomology = e.cohomology := by
  unfold cohomology
  rw [← kappa_natural,cl_cm]
  apply congrArg (kappa Q.sheaf 1 c.total)
  apply cl_eq_mk
  funext t
  apply Subtype.ext
  funext p
  exact h (t 0) (t 1) p.val (p.property 0) (p.property 1)

end Cycle

end
end ANNS.ChapterIV.GermCohomology
