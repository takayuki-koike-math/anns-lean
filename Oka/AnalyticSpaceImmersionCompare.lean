module

public import Oka.AnalyticSpaceImmersionKernel

/-! Comparison of two closed quotients represented on the same source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace ClosedImmersion

variable {i : W ⟶ X} {f : X ⟶ Y} (b : ClosedImmersion (i ≫ f))
variable (w : W)

include b in
theorem onto_modulo (s : X.LocalRing (i.base w)) :
    ∃ t : Y.LocalRing (f.base (i.base w)), f.stalkMap (i.base w) t - s ∈ RingHom.ker (i.stalkMap w) := by
  obtain ⟨t,ht⟩ := b.onto w (i.stalkMap w s)
  exact ⟨t,RingHom.mem_ker.mpr (by rw [map_sub,← comp_stalk,ht,sub_self])⟩

theorem comap_kernel :
    Ideal.comap (f.stalkMap (i.base w)) (RingHom.ker (i.stalkMap w)) =
      RingHom.ker ((i ≫ f).stalkMap w) := by
  ext s
  rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.mem_ker]
  exact iff_of_eq (congrArg (· = 0) (comp_stalk i f w s).symm)

include b in
theorem quotient_bijective {I : Ideal (Y.LocalRing (f.base (i.base w)))}
    {J : Ideal (X.LocalRing (i.base w))} (e : I = RingHom.ker ((i ≫ f).stalkMap w))
    (d : J = RingHom.ker (i.stalkMap w)) (l : I ≤ J.comap (f.stalkMap (i.base w))) :
    Function.Bijective (Ideal.quotientMap J (f.stalkMap (i.base w)) l) := by
  subst I
  subst J
  constructor
  · intro s t h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [Ideal.quotientMap_mk,Ideal.quotientMap_mk,Ideal.Quotient.eq,← map_sub] at h
    exact Ideal.Quotient.eq.mpr ((comap_kernel (f := f) (i := i) w).le h)
  intro t
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨x,h⟩ := b.onto_modulo w y
  exact ⟨Ideal.Quotient.mk _ x,Ideal.Quotient.eq.mpr h⟩
end ClosedImmersion
end Oka.Grauert.AnalyticSpace
