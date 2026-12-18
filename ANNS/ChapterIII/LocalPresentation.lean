module

public import ANNS.ChapterIII.StalkCoherenceCriterion
public import ANNS.ChapterIII.SimultaneousLifts

/-! # ANNS III.2.36. Common local lifts and generators of the defining ideal -/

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

variable (J : DefiningIdeal R)

theorem local_presentation (h : LocallyFinitelyGenerated J.asModule) (s : I → J.ring (J.pre U))
    (hp : x ∈ U) :
    ∃ (V : Opens R.space) (v : V ≤ U), x ∈ V ∧ ∃ (n : ℕ)
      (f : I → Sections R.space V) (g : Fin n → Sections R.space V),
      (∀ i, J.restriction V (f i) =
        J.restrict (homOfLE (show J.pre V ≤ J.pre U from fun _ hy ↦ v hy)) (s i)) ∧
      (∀ y (hy : y ∈ V), J.atPoint y = Ideal.span (Set.range fun k ↦ germAt R hy (g k))) := by
  obtain ⟨W,w,hw,a,ha⟩ := J.common_lift s hp
  obtain ⟨D,hd,n,b,hb⟩ := h x
  let V := W ⊓ D
  have j : V ≤ W := inf_le_left
  have l : V ≤ D := inf_le_right
  refine ⟨V,j.trans w,⟨hw,hd⟩,n,
    fun i ↦ R.space.presheaf.map (homOfLE j).op (a i),
    fun k ↦ R.space.presheaf.map (homOfLE l).op (b k).val,fun i ↦ ?_,fun y hy ↦ ?_⟩
  · exact Subtype.ext (funext fun p ↦ (J.proj_res (homOfLE j) p.val p.property (a i)).trans
      (congrArg (fun t : J.ring (J.pre W) ↦ t.val ⟨p.val,j p.property⟩) (ha i)))
  · simp only [germAt_res]
    exact J.atPoint_span b hb (l hy)

theorem lifted_germ (v : V ≤ U) (f : Sections R.space V) (s : J.ring (J.pre U))
    (hf : J.restriction V f =
      J.restrict (homOfLE (show J.pre V ≤ J.pre U from fun _ hy ↦ v hy)) s)
    (p : J.base) (hp : p.val ∈ V) :
    J.germRestrict p (germAt R hp f) =
      germAt J.object (U := J.pre U) (x := p) (v hp) s := by
  refine (J.germRestrict_apply p hp f).trans ?_
  rw [hf]
  exact J.presheaf.germ_res_apply (homOfLE (show J.pre V ≤ J.pre U from fun _ hy ↦ v hy)) p hp s

end QuotientCoherence

end ANNS.ChapterIII.ComplexGeometry
