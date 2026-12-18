module

public import Oka.AnnihilatorStalk
public import Oka.StalkVanish
public import Oka.PrincipalDerivedEpi

/-! The annihilator becomes the unit ideal exactly off the support for finite type modules. -/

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

theorem top_iff (h : M.IsFiniteType) :
    atPoint c M p = ⊤ ↔ p ∉ moduleSupport M := by
  let _ := structureAt c M p
  rw [Ideal.eq_top_iff_one,mem_iff]
  constructor
  · intro t
    apply Relative.off_of_germs h
    intro U hp s
    have e : (1 : stalk S p) • ComplexStalk.germ c M hp s = 0 := t _
    rw [one_smul] at e
    obtain ⟨V,hv,i,hi⟩ := ComplexStalk.vanishes e
    exact ⟨V,hv,i,hi⟩
  intro t x
  exact (Principal.off_stalk c p t).elim _ _

theorem support (h : M.IsFiniteType) :
    {p | atPoint c M p ≠ ⊤} = moduleSupport M :=
  Set.ext fun _ => (top_iff c h).not.trans not_not
end Oka.Grauert.StalkAnnihilator
