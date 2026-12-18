module

public import ANNS.ChapterIII.RelationProjection
public import ANNS.ChapterIII.UnitStalk

/-! # ANNS III.2.36. Relations generated on all stalks of one open neighbourhood -/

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

namespace QuotientCoherence

variable {I L N : Type} [Fintype I] [Fintype L] [Fintype N]

variable {B C : Type} [Ring B] [Ring C]

theorem Generates.map {s : I → B} {G : L → I → B} (h : Generates s G) (e : B ≃+* C) :
    Generates (fun i ↦ e (s i)) (fun l i ↦ e (G l i)) := by
  constructor
  · intro l
    simpa only [map_sum,map_mul,map_zero] using congrArg e (h.relations l)
  intro a ha
  have he := congrArg e.symm ha
  simp only [map_sum,map_mul,RingEquiv.symm_apply_apply,map_zero] at he
  obtain ⟨b,hb⟩ := h.spans (fun i ↦ e.symm (a i)) he
  refine ⟨fun l ↦ e (b l),fun i ↦ ?_⟩
  simpa only [map_sum,map_mul,RingEquiv.apply_symm_apply] using congrArg e (hb i)

abbrev germAt (R : LocRingSpC) {U : Opens R.space} {x : R.space}
    (hx : x ∈ U) : Sections R.space U →+* LocalRing R x :=
  (R.space.presheaf.germ U x hx).hom

def LocalRelations (R : LocRingSpC) {U : Opens R.space}
    (s : I → Sections R.space U) (p : R.space) : Prop :=
  ∃ (V : Opens R.space) (i : V ≤ U), p ∈ V ∧ ∃ (L : Type) (_ : Fintype L)
    (G : L → I → Sections R.space V), ∀ x (hx : x ∈ V),
    Generates (fun k ↦ germAt R (i hx) (s k)) (fun l k ↦ germAt R hx (G l k))

theorem local_relations (h : CoherentRing (structureSheaf R)) (s : I → Sections R.space U)
    (hp : x ∈ U) : LocalRelations R s x := by
  obtain ⟨V,i,hv,L,fl,G,hG,gen⟩ := scalar_generators (R := structureSheaf R) (U := U) h s x hp
  refine ⟨V,i,hv,L,fl,G,fun y hy ↦ ?_⟩
  have hh : Generates (fun k ↦ germR (structureSheaf R) (i hy) (s k))
      (fun l k ↦ germR (structureSheaf R) hy (G l k)) := by
    refine ⟨fun l ↦ ?_,gen y hy⟩
    have e := congrArg (germR (structureSheaf R) hy) (hG l)
    simpa only [map_sum,map_mul,germR_res,map_zero] using e
  have he := hh.map (forgetStalk R y).symm
  have eg {W : Opens R.space} (hw : y ∈ W) (s : Sections R.space W) :
      (forgetStalk R y).symm (germR (structureSheaf R) hw s) = germAt R hw s :=
    (forgetStalk R y).symm_apply_eq.mpr (forgetStalk_germ (R := R) hw s).symm
  simpa only [eg] using he

end QuotientCoherence

end ANNS.ChapterIII.ComplexGeometry
