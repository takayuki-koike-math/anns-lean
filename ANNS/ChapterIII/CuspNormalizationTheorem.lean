module

public import ANNS.ChapterIII.CuspStalkPullback
public import ANNS.ChapterIII.NormalizationRecognition

/-! # III.2.168. Intrinsic normalization, the image of its pullback, and the weak parameter -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Set Filter Oka.Grauert Oka.Grauert.AnalyticSpace Oka.Grauert.Normalize
open Oka.Grauert.Normalize.Cuspidal Oka.Transfer
open scoped Topology
open Oka.Grauert.StalkRing Oka.HolGerm
open Oka (HolGerm)

attribute [local instance] cuspCompact lineCompact

abbrev functions := Normalization.modelFunctions cusp_complex reduced

theorem recover : functions = target := OkaSpace.recover_functions recognized.target

def onModel : Oka.Grauert.Map source functions parametrization where
  ringMap := morphism.ringMap
  ev := by
    intro U s t
    exact (morphism.ev s t).trans (OkaSpace.section_value curveModel
      ⟨parametrization t,t.property⟩ s).symm

theorem change_functions {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A C : Oka.Stein.Functions X} {B : Oka.Stein.Functions Y}
    {j : TopCat.of Y ⟶ TopCat.of X} {u : Oka.Grauert.Map B A j}
    {v : Oka.Grauert.Map B C j} (a : IsNormalization u) (e : A = C) :
    IsNormalization v := by
  subst C
  exact ⟨a.target,a.source,a.normal,a.proper,a.onto,a.finite,a.dense,a.regular⟩

theorem onModel_normalization : IsNormalization onModel :=
  change_functions recognized recover.symm

theorem intrinsic : Normalization.IsNormalization cusp_complex reduced ν :=
  Normalization.recognize cusp_complex reduced recognized.source onModel onModel_normalization

theorem weak_example :
    Continuous parameter ∧ (∀ x, Weak functions x parameter) ∧ ¬ Hol functions origin parameter := by
  rw [recover]
  exact continuous_weak_not_holomorphic

theorem exercise :
    Normalization.IsNormalization cusp_complex reduced ν ∧
      (∀ (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0), ofFun f hf ∈ Set.range pullback ↔
        HasDerivAt f 0 0) ∧
      Continuous parameter ∧ (∀ x, Weak functions x parameter) ∧
        ¬ Hol functions origin parameter :=
  ⟨intrinsic,fun _ hf ↦ stalk_range hf,weak_example⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization

