module

public import ANNSUedaBridge.GermAdjust

/-! # ANNS IV.6.10. A representative of a kernel class after a change of frames. -/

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
variable {P : Coeff E} {Q : Coeff B}
    (f : ∀ p,E p →+ B p)
    (hf : ∀ {W : Opens Y} {a : (p : W) → E p.val}, P.pred a →
      Q.pred (fun p => f p.val (a p)))

def LocalLift (P : Coeff E) (Q : Coeff B) (f : ∀ p,E p →+ B p) : Prop :=
  ∀ {W : Opens Y} (a : Q.group W) (p : W),
    ∃ (V : Opens Y) (_ : p.val ∈ V) (i : V ≤ W) (b : P.group V),
      ∀ q : V, f q.val (b.val q) = a.val ⟨q.val,i q.property⟩

variable (hl : LocalLift P Q f)

include hl in
theorem frame_refinement {T : I → Opens Y} (ht : iSup T = ⊤)
    (a : ∀ i,Q.group (T i)) :
    ∃ (V : Y → Opens Y) (_ : iSup V = ⊤) (r : Refinement (X := TopCat.of Y) T V)
      (b : ∀ i,P.group (V i)), ∀ i (p : V i),
        f p.val ((b i).val p) = (a (r.index i)).val ⟨p.val,r.le i p.property⟩ := by
  choose k hk using fun p : Y => Opens.mem_iSup.mp (ht.ge (show p ∈ (⊤ : Opens Y) from trivial))
  choose U hu j b hb using fun p : Y => hl (a (k p)) ⟨p,hk p⟩
  exact ⟨U,top_unique (fun p _ => Opens.mem_iSup.mpr ⟨p,hu p⟩),⟨k,j⟩,b,hb⟩

include hl in
theorem adjust_to_kernel {T : I → Opens Y} (c : Cycle P T)
    (h : P.induce Q f hf c.cohomology = 0) :
    ∃ (V : Y → Opens Y) (d : Cycle P V), d.cohomology = c.cohomology ∧
      ∀ i j p (hi : p ∈ V i) (hj : p ∈ V j), f p (d.val i j p hi hj) = 0 := by
  have e : (c.transform Q f hf).cohomology = 0 := (c.transformed Q f hf).trans h
  obtain ⟨a,ha⟩ := (c.transform Q f hf).zero_iff_glues.mp e
  obtain ⟨V,hv,r,b,hb⟩ := frame_refinement f hl c.total a
  refine ⟨V,(c.over hv r).adjust b,((c.over hv r).adjust_class b).trans (c.over_class hv r),?_⟩
  intro i j p hi hj
  change f p (c.val (r.index i) (r.index j) p (r.le i hi) (r.le j hj) +
    (b j).val ⟨p,hj⟩ - (b i).val ⟨p,hi⟩) = 0
  rw [map_sub,map_add]
  exact sub_eq_zero.mpr (((congrArg₂ (· + ·) rfl (hb j ⟨p,hj⟩)).trans
    (ha (r.index i) (r.index j) p (r.le i hi) (r.le j hj)).symm).trans (hb i ⟨p,hi⟩).symm)

end Coeff

end
end ANNS.ChapterIV.GermCohomology
