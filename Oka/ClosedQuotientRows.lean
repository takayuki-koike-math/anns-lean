module

public import Oka.ClosedQuotientStructure
public import Oka.ReductionCoherence

/-! Finite rows of quotient coefficients have a simultaneous local lift. Finite generation descends from the ambient direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {M N : SheafOfModules.{0} (sheaf D F E)}

theorem subopen (i : P ≤ Restriction.cut E U) : ∃ V : Opens Y, V ≤ U ∧ Restriction.cut E V = P := by
  obtain ⟨W,rfl⟩ := ambient P
  exact ⟨W ⊓ U,inf_le_right,show Restriction.cut E W ⊓ Restriction.cut E U = Restriction.cut E W from inf_eq_left.mpr i⟩

theorem row [Fintype I] (a : I → Coeff (sheaf D F E) P) (hp : p ∈ P) (hu : p.val ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U), p.val ∈ V ∧
      ∃ (j : Restriction.cut E V ≤ P) (s : I → Coeff S V),
        ∀ t, project D F E V (s t) = ρ (sheaf D F E) j (a t) := by
  have o : ∃ V : Opens Y, V ≤ U ∧ p.val ∈ V ∧ Restriction.cut E V ≤ P := by
    obtain ⟨W,rfl⟩ := ambient P
    exact ⟨W ⊓ U,inf_le_right,⟨hp,hu⟩,cut_le E inf_le_left⟩
  obtain ⟨Z,z,hz,r⟩ := o
  choose V hv _ j s e using fun t => local_project D F (a t) hp hu
  obtain ⟨W,i,hw,k⟩ := refine_all hz hv
  refine ⟨W,i.trans z,hw,(cut_le E i).trans r,fun t => ρ S (k t) (s t),fun t => ?_⟩
  rw [project_res,← e t,Transfer.rr]

theorem finite_of_direct (k : (push (projection D F E) M).IsFiniteType) : M.IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨U,hu,I,fI,s,g⟩ := generating k p.val
  refine ⟨Restriction.cut E U,hu,I,fI,fun t => upstairs (projection D F E) M U (s t),?_⟩
  intro P i a x hx
  obtain ⟨V,j,rfl⟩ := subopen i
  obtain ⟨W,l,hw,b,e⟩ := g.expand j ((upstairs (projection D F E) M V).symm a) x.val hx
  refine ⟨Restriction.cut E W,cut_le E l,hw,?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun t => project D F E W (b t),?_⟩
  have t := congrArg (upstairs (projection D F E) M W) e
  rw [map_sum,up_rst,AddEquiv.apply_symm_apply] at t
  exact t
end Oka.Grauert.ClosedQuotient
