module

public import Oka.AnnihilatorStalk
public import Oka.IdealFamilyLocal

/-! The annihilator ideals of a coherent sheaf form a locally finitely generated system of ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkAnnihilator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf ComplexStalk StalkModule StalkRing Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I J : Type} [Fintype I] [Fintype J]
variable {M N : SheafOfModules.{0} S}
variable {B : Functions Y} (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)

include D in
theorem equations (h : Coherent S M) : IdealFamily.Local (atPoint c M) := by
  intro p
  obtain ⟨U,hp,I,fi,s,hs⟩ := generating h.1 p
  obtain ⟨V,i,hv,J,fj,g,hg,e⟩ := solve h s hp
  refine ⟨V,hv,J,fj,g,fun y hy => le_antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨W,k,hw,a,ha,rfl⟩ := realize c hr s i hy
    obtain ⟨T,l,ht,b,hb⟩ := e W k a ha y hw
    let _ := StalkRing.ring D y
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨fun j => StalkRing.germ S ht (b j),?_⟩
    have t := congrArg (StalkRing.germ S ht) hb
    simpa only [map_sum,map_mul,StalkRing.restrict] using t
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact from_generators D c hs (hg j) hy
end Oka.Grauert.StalkAnnihilator
