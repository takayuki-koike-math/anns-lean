module

public import Oka.NormalizeDualCutResidues
public import Oka.NormalizeCuspStalkResidue
public import Oka.NormalizeCuspBranch
public import Oka.AnalyticSpaceNormalizationFlat

/-! The cusp cut by the square of its uniformizing parameter has dual-number local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize.Cuspidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Second FiniteMap AnalyticSpace
attribute [local instance] branchLC
local notation "R" => baseStalk target origin
local notation "S" => imageStalk target origin
local notation "ι" => algebraMap R S

abbrev curveSpace : AnalyticSpace := ofReduced recognized.target

theorem equation_exists : ∃ d : R, comparison.larger (ι d) = parameter ^ 2 := by
  have h : comparison.larger.symm (parameter ^ 2) ∈ Conductor.upper R S := by
    rw [comparison.upper_ideal,Ideal.mem_comap]
    exact (comparison.larger.apply_symm_apply _).symm ▸ square_in
  obtain ⟨d,e⟩ := Conductor.upper_range R S h
  exact ⟨d,(congrArg comparison.larger e).trans (comparison.larger.apply_symm_apply _)⟩

def equation : R := Classical.choose equation_exists

theorem equation_square : comparison.larger (ι equation) = parameter ^ 2 :=
  Classical.choose_spec equation_exists

theorem equation_principal : Conductor.upper R S = Ideal.span {ι equation} := by
  rw [comparison.upper_ideal,upper_principal,← equation_square]
  have h := Ideal.comap_map_of_bijective comparison.larger.toRingHom comparison.larger.bijective
    (I := Ideal.span {ι equation})
  rw [Ideal.map_span,Set.image_singleton] at h
  exact h

theorem lower_local : conductorIdeal target origin = StalkRing.maximal curveSpace.T origin := by
  let _ : IsLocalRing R := curveSpace.localRing origin
  rw [StalkRing.maximal_eq curveSpace.T curveSpace.atlas]
  exact IsLocalRing.eq_maximalIdeal conductor_isMaximal

def transverse : Conductor.DualCut R S :=
  Conductor.DualCut.ofResidues baseResidue imageResidue (curveSpace.scalarAt origin)
    (fun r => ⟨curveSpace.residue origin r,by
      change _ ∈ conductorIdeal target origin
      rw [lower_local,StalkRing.mem_maximal]
      change curveSpace.residue origin _ = _
      rw [map_sub]
      exact sub_eq_zero.mpr (curveSpace.residue_scalar origin _).symm⟩)
    (scalar_injective recognized.target origin) equation equation_principal
    (by
      obtain ⟨d,hd,e⟩ := conductor_regular recognized.target origin
      exact ⟨ι d,scalar_regular recognized.target hd,e⟩)
    conductor_formula

abbrev cutIdeal : Ideal R := Ideal.span {equation}

theorem cut_eq : cutIdeal = RingHom.ker transverse.cut := transverse.cut_kernel.symm

def cutDual : (R ⧸ cutIdeal) ≃+* DualNumber ℂ := transverse.dual

theorem cut_strict : cutIdeal < StalkRing.maximal curveSpace.T origin :=
  transverse.strict.trans_eq lower_local

theorem cut_square : StalkRing.maximal curveSpace.T origin ^ 2 ≤ cutIdeal := by
  rw [← lower_local]
  exact transverse.square_le
end Oka.Grauert.Normalize.Cuspidal
