module

public import Oka.GrauertLocalCountable
public import Oka.AtlasIdeal
public import Oka.LocalGrauert

/-! Oka I and II on any locally embedded reduced analytic space. Coherence is checked on smaller Stein chart neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}

variable {E : Set X}

theorem Atlas.small_stein (a : Atlas A) (x : X) (U : Opens X) (h : x ∈ U) :
    ∃ V : Opens X, V ≤ U ∧ x ∈ V ∧ T2Space V ∧ SecondCountableTopology V ∧ SteinOpen A V := by
  obtain ⟨D,d,_,_,e⟩ := a.presentations x
  let _ : T2Space D := e.embedding.t2Space
  let _ : SecondCountableTopology D := e.embedding.secondCountableTopology
  obtain ⟨V,i,v,s⟩ := a x (U ⊓ D) ⟨h,d⟩
  have j : (V : Set X) ⊆ D := i.trans inf_le_right
  exact ⟨V,i.trans inf_le_left,v,(Topology.IsEmbedding.inclusion j).t2Space,
    (Topology.IsEmbedding.inclusion j).secondCountableTopology,s⟩

theorem Atlas.structure_coherent (a : Atlas A) :
    Coherent A.R (SheafOfModules.unit A.R) := by
  let _ := a.locallyCompact
  apply coherent_of_basis
  intro x U h
  obtain ⟨V,i,v,t,k,s⟩ := a.small_stein x U h
  let _ := V.isOpen.locallyCompactSpace
  exact ⟨V,i,v,IsStein.structure_coherent s⟩

theorem Atlas.vanishing_coherent (a : Atlas A) (h : AnalyticSubset A E) :
    Coherent A.R (A.vanishingIdeal E) :=
  coherent_of_mono A.R (A.ideal E).ι (a.ideal_finite h) a.structure_coherent

theorem Atlas.quotient_coherent (a : Atlas A) (h : AnalyticSubset A E) :
    Coherent A.R (Remmert.QuotientSheaf A E) :=
  cokernel_coherent _ (a.ideal_finite h) a.structure_coherent

theorem Atlas.analytic_iff_coherent (a : Atlas A) :
    AnalyticSubset A E ↔ IsClosed E ∧ Coherent A.R (A.vanishingIdeal E) :=
  ⟨fun h => ⟨h.closed,a.vanishing_coherent h⟩,
    fun h => a.analytic_iff.mpr ⟨h.1,h.2.1⟩⟩
end Oka.Grauert
