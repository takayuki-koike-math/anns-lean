module

public import ANNSUedaBridge.SteinSequence

/-! # ANNS IV.1.38. Existence of (276) and its locally convex topology for O in degree one. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

namespace Shrinking

variable [T2Space X] {J : Type} {Ω : Set X}

/-- A single choice of finite index set suffices at every stage. -/
theorem of_cover (A : Cover C J Ω) (hc : IsCompact C) : Nonempty (SteinSequence C) := by
  classical
  choose T ht hr using fun x : C => Tube.choose A x
  let W (x : C) := {y | y ∈ (T x).carrier ∧ ‖(T x).shift y‖ < (T x).R / 2}
  have hw : C ⊆ ⋃ x : C,W x := fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,ht ⟨y,hy⟩,hr ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover W (fun x => (T x).anchor) hw
  let e := (Fintype.equivFin s).symm
  let B (i : Fin (Fintype.card s)) := T (e i).val
  refine ⟨⟨_,fun n i => (B i).patch n,fun n i => ((B i).domain n).small,?_,
    fun n i => (B i).compact_closure n,fun n i => (B i).smaller (Nat.lt_succ_self _),?_,?_⟩⟩
  · intro n y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hs hy)
    obtain ⟨a,h⟩ := mem_iUnion.mp hx
    refine ⟨e.symm ⟨x,a⟩,?_⟩
    dsimp only [B]
    rw [e.apply_symm_apply]
    exact (T x).core hy h.1 h.2 n
  · intro V hv
    exact eventually_all.mpr (fun i => (B i).eventually_inside hv)
  · intro n t h
    exact (ChartDomain.intersection (fun i => (B i).patch n) t h
      (fun i _ => (B i).domain n)).stein

/-- IV.1.38 for compact reduced curves in complex surfaces. -/
theorem lemma_1_38 (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    Nonempty (SteinSequence C) :=
  of_cover (classicalDefiningCover C hr (Manuscript.surfaceCartanCore_from_anns X).cartier) hc

/-- A concrete witness to (276) giving the intrinsic topology (278). -/
theorem exists_presentation (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    ∃ S : SteinSequence C,Families.Generates S.panels ∧
      Families.topology S.panels = Families.natural C := by
  obtain ⟨S⟩ := lemma_1_38 hr hc
  exact ⟨S,Families.generates_of_stein S.panels hc S.steinCofinal,S.topology hr hc⟩

end Shrinking

end
end ANNS.ChapterIV.JetTopology
