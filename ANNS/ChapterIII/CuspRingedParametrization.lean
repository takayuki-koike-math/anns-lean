module

public import ANNS.ChapterIII.CuspDescentCriterion
public import ANNS.ChapterIII.NormalizationTheorem
public import Oka.AnalyticSpaceReduced

/-! # III.2.168. The normalization of the cusp as a morphism in the category of ANNS -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Set Filter Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Grauert.Normalize
open Oka.Grauert.Normalize.Cuspidal Oka.Transfer
open scoped Topology
local instance cuspCompact : LocallyCompactSpace Oka.Cusp.curve :=
  (Oka.Stein.locallyClosed Cuspidal.analytic).locallyCompactSpace
local instance lineCompact : LocallyCompactSpace Oka.Cusp.line :=
  (Oka.Stein.locallyClosed Oka.Cusp.finite.space).locallyCompactSpace

abbrev lineModel : AnalyticSpace := ofReduced recognized.source
abbrev curveModel : AnalyticSpace := ofReduced recognized.target
abbrev affineLine := OkaSpace.object lineModel
abbrev curve := OkaSpace.object curveModel

def arrow : lineModel ⟶ curveModel := ofMap recognized.source recognized.target morphism

def ν : affineLine ⟶ curve := OkaSpace.map arrow

theorem line_complex : IsComplexSpace affineLine := OkaSpace.complex lineModel
theorem cusp_complex : IsComplexSpace curve := OkaSpace.complex curveModel

theorem value (t : Oka.Cusp.line) : (show Oka.Cusp.curve from ν.val.base t).val =
    (t.val ^ 2,t.val ^ 3) := rfl

theorem finite : ComplexGeometry.Atlas.Ramification.FiniteMap ν :=
  ⟨recognized.proper,recognized.finite.finite⟩

theorem bijective : Function.Bijective ν.val.base := Cuspidal.bijective

theorem normal : Normalization.NormalSpace affineLine := by
  intro x
  let e : ComplexGeometry.LocalRing affineLine x ≃+* lineModel.LocalRing x :=
    OkaSpace.atStalk lineModel x
  let : CommRing (lineModel.LocalRing x) := AnalyticSpace.localComm lineModel x
  exact Normalization.normal_transport e.symm
    ((normalAt_iff_domain recognized.source).mp (recognized.normal x))

theorem reduced : Reduced curve := by
  intro x
  let e : ComplexGeometry.LocalRing curve x ≃+* curveModel.LocalRing x :=
    OkaSpace.atStalk curveModel x
  let : CommRing (curveModel.LocalRing x) := AnalyticSpace.localComm curveModel x
  let : IsReduced (curveModel.LocalRing x) := reduced_stalk target x
  exact isReduced_of_injective e e.injective

theorem singular_normality (x : Oka.Cusp.curve) :
    Normalization.NormalPoint curve x ↔ x ≠ origin := by
  let e : ComplexGeometry.LocalRing curve x ≃+* curveModel.LocalRing x :=
    OkaSpace.atStalk curveModel x
  let : CommRing (curveModel.LocalRing x) := AnalyticSpace.localComm curveModel x
  rw [← Cuspidal.normal_iff x, normalAt_iff_domain recognized.target]
  exact ⟨Normalization.normal_transport e,Normalization.normal_transport e.symm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

