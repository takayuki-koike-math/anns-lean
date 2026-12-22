module

public import ANNS.ChapterIII.NadelLocalFields
public import ANNS.ChapterIII.NadelWeakFunctional
public import ANNS.ChapterIII.PartitionFriedrichs

/-! # ANNS III.2.135. Compactly localized coefficient functionals -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoff_on (P : Presentation A V 1) (b : A.Pure n) (hs : IsCompact S) :
    ∃ c : Cutoff P, ∀ y ∈ S,c.toMultiplier.val y = 1 := by
  let := b.charted
  let := b.real ∞
  have : LocallyCompactSpace X := A.locallyCompact
  obtain ⟨L,hL,hc,_⟩ := exists_compact_between hs isOpen_univ (subset_univ S)
  obtain ⟨f,hf,hs',_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H n) (n := ⊤) hs.isClosed hc
  refine ⟨⟨f,Hodge.smooth_weight P b f.contMDiff,HasCompactSupport.intro hL hs'⟩,?_⟩
  intro y hy
  change (f y : ℂ) = 1
  rw [show f y = 1 from (hf.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds,Complex.ofReal_one]

variable (d : P.Inside ⊤) (ψ : Test d.val.domain)

theorem coord_plateau (c : Cutoff P)
    (hc : ∀ y ∈ d.val.e.symm '' tsupport (⇑ψ),c.toMultiplier.val y = 1)
    (i : Slot d.val.dim 1 p q) (u : L2Forms g h p q) :
    coordinateDistr g h d i (scalarMap g h c.toMultiplier p q u) ψ =
      coordinateDistr g h d i u ψ := by
  have h₁ := (coord_continuous g h d i ψ).comp (scalarMap g h c.toMultiplier p q).continuous
  refine closure_minimal ?_ (isClosed_eq h₁ (coord_continuous g h d i ψ)) (embed_dense g h p q u)
  rintro _ ⟨v,rfl⟩
  simp only [mem_ofPred_eq,Function.comp_apply,scalarMap_apply]
  rw [coordinateDistr_apply g h d i (represents_test g h _),
    coordinateDistr_apply g h d i (represents_test g h v),
    Represents.coeffDistribution_apply g h d (represents_test g h _) i,
    Represents.coeffDistribution_apply g h d (represents_test g h v) i]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport (⇑ψ)
  · simp only [fieldCoeff,scalarTest_point,hc _ (mem_image_of_mem _ hz),one_smul]
  simp only [image_eq_zero_of_notMem_tsupport hz,mul_zero]

theorem action_plateau (t : Bidegree.Alg d.val.dim) (i : Fin 1) (p q : ℕ) :
    ∃ c : Cutoff P, ∀ u : L2Forms g h p q, action d.val.domain
      ((asDistribution g h p q (scalarMap g h c.toMultiplier p q u)).val d i) (ψ ⊗ₜ[ℂ] t) =
      action d.val.domain ((asDistribution g h p q u).val d i) (ψ ⊗ₜ[ℂ] t) := by
  have hs := ψ.hasCompactSupport.isCompact.image_of_continuousOn (d.val.e.continuousOn_symm.mono
    (show tsupport (⇑ψ) ⊆ d.val.e.target from fun z hz => (ψ.tsupport_subset hz).1))
  obtain ⟨c,hc⟩ := cutoff_on P b hs
  refine ⟨c,fun u => ?_⟩
  change action d.val.domain (l2Column g h d (scalarMap g h c.toMultiplier p q u) i)
    (ψ ⊗ₜ[ℂ] t) = action d.val.domain (l2Column g h d u i) (ψ ⊗ₜ[ℂ] t)
  simp only [l2Column,writeCoeffs,map_sum,LinearMap.sum_apply,action_basic,coord_plateau g h d ψ c hc]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
