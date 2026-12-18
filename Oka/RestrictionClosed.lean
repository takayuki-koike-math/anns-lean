module

public import Oka.RestrictionUnitStalk

/-! For a closed subspace the direct image vanishes outside the subset and the restriction unit is an epimorphism for arbitrary modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (h : IsClosed E)
include h

theorem outside (K : SheafOfModules.{0} (B.induced E).R) (y : Y) (hy : y ∉ E)
    (x : ComplexStalk.G c (push (map D E) K) y) : x = 0 := by
  let U : Opens Y := ⟨Eᶜ,h.isOpen_compl⟩
  obtain ⟨V,i,hv,s,rfl⟩ := ComplexStalk.repr x (show y ∈ U from hy)
  have e : s = 0 := by
    change upstairs (map D E) K V s = (0 : Sec K (cut E V))
    apply germ_ext (inducedScalars D c E)
    intro z
    exact False.elim ((show z.val.val ∉ E from i z.property) z.val.property)
  rw [e,ComplexStalk.at_zero]

theorem epi_unit (M : SheafOfModules.{0} S) : Epi (unit D c M E) := by
  apply (FormalLifts.stalk_epi c _).2
  intro y x
  by_cases hy : y ∈ E
  · exact unit_onto D c M (⟨y,hy⟩ : E) x
  · exact ⟨0,(map_zero _).trans (outside D c h _ y hy x).symm⟩
end Oka.Grauert.Restriction
