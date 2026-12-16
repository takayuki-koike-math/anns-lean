module

public import Oka.ResidueRelations
public import Oka.SolvedRelations

/-! Presenting analytic stalks by the germs of sections and their local relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


abbrev germs (s : I → Sec M U) (hp : p ∈ U) : I → G c M p :=
  fun j => ComplexStalk.germ c M hp (s j)

abbrev combine (s : I → Sec M U) (hp : p ∈ U) :
    let _ := structureAt c M p
    (I → stalk S p) →ₗ[stalk S p] G c M p :=
  let _ := structureAt c M p
  Fintype.linearCombination (stalk S p) (germs c s hp)

theorem combine_germs (s : I → Sec M U) (i : V ≤ U) (hp : p ∈ V) (r : Row S I V) :
    combine c s (i hp) (StalkRing.germ S hp ∘ r) =
      ComplexStalk.germ c M hp (∑ j, r j • rst M i (s j)) := by
  let _ := structureAt c M p
  rw [combine,Fintype.linearCombination_apply,at_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,germs,← at_res c i hp (s j)]
  exact act_germ c M hp _ _

theorem germs_generate (hs : Generates M s) (hp : p ∈ U) :
    generates c M p (germs c s hp) := by
  let _ := structureAt c M p
  dsimp only [generates]
  rw [← Fintype.range_linearCombination,LinearMap.range_eq_top]
  intro x
  obtain ⟨V,i,hv,r,rfl⟩ := ComplexStalk.repr x hp
  obtain ⟨W,j,hw,b,hb⟩ := hs.expand i r p hv
  exact ⟨_,(combine_germs c s (j.trans i) hw b).trans
    (by rw [hb,at_res])⟩

theorem realize (s : I → Sec M U) (hp : p ∈ U) (z : I → stalk S p)
    (h : combine c s hp z = 0) (i : V ≤ U) (hv : p ∈ V) :
    ∃ (W : Opens Y) (j : W ≤ V) (hw : p ∈ W) (r : Row S I W),
      Equation M s (j.trans i) r ∧ StalkRing.germ S hw ∘ r = z := by
  obtain ⟨A,k,ha,t,ht⟩ := Locality.represent_family z hv
  have e := (combine_germs c s (k.trans i) ha t).symm
  rw [show StalkRing.germ S ha ∘ t = z from funext ht,h] at e
  obtain ⟨W,hw,j,hj⟩ := ComplexStalk.vanishes e
  refine ⟨W,j.trans k,hw,cut j t,?_,funext fun l => (StalkRing.restrict S j hw _).trans (ht l)⟩
  simpa only [Equation,cut,rst_sum,rst_smul,rst_rst] using hj

end Oka.Grauert.LocalRank
