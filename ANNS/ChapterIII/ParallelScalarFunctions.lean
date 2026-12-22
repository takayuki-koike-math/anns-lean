module

public import ANNS.ChapterIII.FlatSectionIdentification
public import ANNS.ChapterIII.ConstantHarmonicUnit

/-! # ANNS III.2.126. A scalar horizontal section is a locally constant function in the global frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


open IsUnitaryFlat

theorem scalar_local {f : U → H 1} (hp : LocallyParallel (P := ProductBundle.bundle A 1) f) :
    IsLocallyConstant (fun x ↦ f x 0) := by
  let P := ProductBundle.bundle A 1
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨a,ha⟩ := inside P x.property
  let c := adapted a.val ()
  have hx : x.val ∈ c.base := ⟨ha,mem_univ _⟩
  have hu : c.base ≤ U := le_trans inf_le_left a.property
  obtain ⟨t,ht,he⟩ := hp a.val () hu 0
  have eq (y : U) (hy : y.val ∈ c.base) : t.val (c.e y.val) = f y 0 := by
    have h := ht y.val hy
    rwa [ProductBundle.read] at h
  have h₁ : Tendsto (fun y : U ↦ c.e y.val) (𝓝 x) (𝓝 (c.e x.val)) :=
    (c.e.continuousAt (c.source hx)).tendsto.comp continuous_subtypeVal.continuousAt.tendsto
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds (c.base.isOpen.mem_nhds hx),
    h₁.eventually (he _ (c.to_domain hx))] with y hy hf
  exact (eq y hy).symm.trans (hf.trans (eq x hx))

theorem constant_parallel (A : Atlas X) (U : Opens X) :
    LocallyParallel (P := ProductBundle.bundle A 1) (fun _ : U ↦ (1 : H 1)) := by
  intro a i ha j
  refine ⟨oneScalar _,fun x hx ↦ ?_,fun z hz ↦ ?_⟩
  · rw [ProductBundle.read]
    exact one_value ((adapted a i).to_domain hx)
  · exact ((adapted a i).domain.isOpen.eventually_mem hz).mono fun _ hw ↦
      (one_value hw).trans (one_value hz).symm

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
