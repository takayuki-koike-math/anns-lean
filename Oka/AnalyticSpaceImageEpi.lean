module

public import Oka.AnalyticSpaceImageUniversal
public import Oka.AnalyticSpaceDescent

/-! The map to the proper image is proper and epimorphic, and the maps to the stalks of each fibre are jointly injective. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart StalkModule


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) {y : Y} {U V : Opens Y}

variable (h : IsProperMap f.base)

theorem proper : IsProperMap (core f h).base := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(core f h).base.hom.continuous,fun K hc => ?_⟩
  have k : (core f h).base ⁻¹' K = f.base ⁻¹' ((inclusion f h).base '' K) := by
    ext x
    refine ⟨fun p => ⟨(core f h).base x,p,rfl⟩,?_⟩
    rintro ⟨y,hy,e⟩
    have a : y = (core f h).base x := (ideal f h).immersion.closed.injective e
    exact show (core f h).base x ∈ K from a ▸ hy
  rw [k]
  exact h.isCompact_preimage (hc.image (inclusion f h).base.hom.continuous)

theorem detects_zero (z : space f h) (s : (space f h).LocalRing z)
    (k : ∀ (x : X) (e : (core f h).base x = z), (core f h).atPoint x e s = 0) :
    s = 0 := by
  obtain ⟨t,rfl⟩ := (ideal f h).immersion.onto z s
  change t ∈ RingHom.ker ((ideal f h).inclusion.stalkMap z)
  rw [(ideal f h).kernel]
  refine (over f h t).mpr fun x e => ?_
  have r : (core f h).base x = z := (ideal f h).immersion.closed.injective e
  have l : (core f h ≫ inclusion f h).base x = (inclusion f h).base z := e
  exact (DFunLike.congr_fun (at_equal (factorization f h) x l e).symm t).trans
    ((at_comp _ _ _ r rfl l t).trans (k x r))

theorem jointly_injective (z : space f h) (s t : (space f h).LocalRing z)
    (k : ∀ (x : X) (e : (core f h).base x = z),
      (core f h).atPoint x e s = (core f h).atPoint x e t) : s = t := by
  apply sub_eq_zero.mp
  apply detects_zero f h
  exact fun x e => by rw [map_sub,k x e,sub_self]

theorem image_eq {g l : space f h ⟶ Z} (k : core f h ≫ g = core f h ≫ l) : g = l := by
  have i : ∀ z, g.base z = l.base z := by
    intro z
    obtain ⟨x,rfl⟩ := onto f h z
    exact base_apply k x
  apply Hom.ext i
  intro z U p q s
  apply jointly_injective f h
  intro x e
  subst z
  exact (comp_stalk (core f h) g x _).symm.trans
    ((Hom.agree k x U p q s).trans (comp_stalk (core f h) l x _))

instance epi : Epi (core f h) where
  left_cancellation _ _ k := image_eq f h k
end ProperImage
end Oka.Grauert.AnalyticSpace
