module

public import Oka.AnalyticSpaceImmersionCoefficients
public import Oka.AnalyticSpaceBaseUnitKernel
public import Oka.AnalyticSpaceImmersionKernel
public import Oka.IdealFamilyDescent

/-! The restriction unit along a closed immersion presents quotient by its defining ideal for arbitrary coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf Oka.Grauert.AnalyticSpace
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.ClosedImmersion
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open BaseChange ComplexStalk StalkModule
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (h : ClosedImmersion k) (z : Z)
variable (P : SheafOfModules.{0} Y.R) (Q : SheafOfModules.{0} Z.R)

include h in
theorem unit_epi : Epi (Ringed.unit k.lift.σ P) := by
  apply (FormalLifts.stalk_epi Y.scalars _).mpr
  intro y x
  by_cases t : y ∈ range k.base
  · obtain ⟨z,rfl⟩ := t
    obtain ⟨s,r⟩ := unit_onto k z P (h.onto z) (h.stalkEquiv z _ x)
    exact ⟨s,(h.stalkEquiv z _).injective
      ((h.stalk_apply z P _ (Ringed.unit k.lift.σ P) s).trans r)⟩
  refine ⟨0,?_⟩
  apply FibreStalk.injective k.lift.σ Y.scalars Z.scalars _ (RingHom.ext k.constants) h.finite y
  exact funext fun z => (t ⟨z.val,z.property⟩).elim

theorem unit_presents :
    IdealFamily.Presents Y.scalars h.defining.ideal (Ringed.unit k.lift.σ P) := by
  refine ⟨h.unit_epi P,fun y x => ?_⟩
  by_cases t : y ∈ range k.base
  · obtain ⟨z,rfl⟩ := t
    rw [← (h.stalkEquiv z _).map_eq_zero_iff,h.stalk_apply]
    unfold IdealFamily.part
    rw [h.defining_kernel]
    exact unit_kernel k z P (h.onto z) x
  have e : h.defining.ideal y = ⊤ :=
    Classical.byContradiction fun a => t (h.defining_locus.le (show y ∈ h.defining.locus from a))
  let _ := StalkRing.ring Y.T y
  let _ := structureAt Y.scalars P y
  constructor
  · intro _
    unfold IdealFamily.part
    rw [e,Submodule.top_smul]
    exact Submodule.mem_top
  · intro _
    apply FibreStalk.injective k.lift.σ Y.scalars Z.scalars _ (RingHom.ext k.constants) h.finite y
    exact funext fun z => (t ⟨z.val,z.property⟩).elim
end Oka.Grauert.AnalyticSpace.ClosedImmersion
