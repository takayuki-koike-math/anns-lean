module

public import ANNS.ChapterIII.StalkInclusions
public import ANNS.ChapterIII.ZeroIdealModel
public import Oka.SupportReduction

/-! # ANNS III.2.52. Identifying Oka’s module support with the nonzero ideal stalks -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace ThickModel

open Oka Oka.Stein

open Oka.Grauert (ZeroOn moduleSupport)

variable (J : DefiningIdeal R)

theorem vanish_iff : ZeroOn J.asModule U ↔ ∀ x ∈ U, J.atPoint x = ⊥ := by
  constructor
  · intro h x hx
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨V,hv,s,hs,rfl⟩ := (J.mem_atPoint z).mp hz
    let t : Sec J.asModule V := ⟨s,hs⟩
    let W := V ⊓ U
    have i : W ≤ V := inf_le_left
    have e := h (show W ≤ U from inf_le_right) (Transfer.rst J.asModule i t)
    have f : R.space.presheaf.map (homOfLE i).op s = 0 :=
      congrArg (fun a : Sec J.asModule W ↦ a.val) e
    apply Ideal.mem_bot.mpr
    change germAt R hv s = 0
    rw [← germAt_res i (show x ∈ W from ⟨hv,hx⟩) s,f,map_zero]
  intro h V i s
  apply Subtype.ext
  apply (DefiningIdeal.zero_onOpen (R := R) (U := V) s.val).mp
  apply ((DefiningIdeal.zero R).onOpen_iff s.val).mpr
  intro p
  rw [DefiningIdeal.zero_atPoint,← h p.val (i p.property)]
  exact J.germ_mem p.property s.property

theorem support_eq (hf : LocallyFinitelyGenerated J.asModule) :
    moduleSupport J.asModule = {p | J.atPoint p ≠ ⊥} := by
  ext p
  change (¬ ∃ U : Opens R.space, p ∈ U ∧ ZeroOn J.asModule U) ↔ ¬ J.atPoint p = ⊥
  apply not_congr
  constructor
  · rintro ⟨U,hp,hu⟩
    exact (vanish_iff J).mp hu p hp
  intro he
  have i : J.atPoint p ≤ (DefiningIdeal.zero R).atPoint p := by rw [he]; exact bot_le
  have hn := StalkComparison.le_near J (DefiningIdeal.zero R) (J.finite_iff.mp hf p) i
  obtain ⟨D,hd,ho,hp⟩ := mem_nhds_iff.mp hn
  refine ⟨⟨D,ho⟩,hp,(vanish_iff J).mpr fun x hx ↦ eq_bot_iff.mpr ?_⟩
  exact (hd hx).trans (DefiningIdeal.zero_atPoint x).le

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
