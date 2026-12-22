module

public import ANNS.ChapterIII.PlateauFrame

/-! # ANNS III.2.113. Almost-everywhere separation by the local finite test frames -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

omit [BorelSpace X] [T2Space X] in
theorem ae_of_neighborhoods {μ : Measure X} {Q : X → Prop}
    (H : ∀ x,∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ,y ∈ U → Q y) : ∀ᵐ y ∂μ,Q y := by
  choose U hu hp using H
  obtain ⟨D,hd,he⟩ := isLindelof_univ.elim_countable_subcover
    (fun x ↦ interior (U x)) (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  filter_upwards [(ae_ball_iff hd).mpr (fun x _ ↦ hp x)] with y hy
  obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (he (mem_univ y))
  exact hy x hx (interior_subset hm)

theorem fibre_ae_ext {f k : ∀ x,Fibre g h p q x}
    (he : ∀ v : Tests P p q,∀ᵐ x ∂dV g,
      ⟪f x,atFibre g h p q x v⟫_ℂ = ⟪k x,atFibre g h p q x v⟫_ℂ) :
    ∀ᵐ x ∂dV g,f x = k x := by
  apply ae_of_neighborhoods
  intro x
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  obtain ⟨c,hc⟩ := cut_at b ha
  refine ⟨{y | y ∈ a.val.base ∧ c.val y = 1},
    inter_mem (a.val.base.isOpen.mem_nhds ha) hc,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i : Slot a.val.dim r p q ↦ he (c.test i))]
    with y hy hmem
  apply ext_inner_right ℂ
  intro v
  obtain ⟨t,rfl⟩ := atFibre_onto g h p q y v
  let z : a.val.domain := ⟨_,a.val.to_domain hmem.1⟩
  have hz : a.val.e.symm z = y := a.val.e.left_inv (a.val.source hmem.1)
  have ht := local_basis g h c z (by rw [hz];exact hmem.2) t
  rw [hz] at ht
  rw [ht,inner_sum,inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right,inner_smul_right,hy]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
