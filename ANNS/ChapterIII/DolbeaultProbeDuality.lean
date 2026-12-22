module

public import ANNS.ChapterIII.DolbeaultProbeSystem

/-! # ANNS III.2.120. The local transposed equation and elliptic regularity, without a global inverse -/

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

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)

namespace DisplayProbe.LaplaceChart
open LocalDolbeault TensorProduct ANNS.EllipticLocal
variable {p q} (a : P.Inside ⊤) (l : Slot a.val.dim r p q) (φ : Bidegree.Test a.val.domain)
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [CompactSpace X]
variable (L : D.Global p q →L[ℂ] ℂ)

def localized (i : Rows a p q) : LocalDistribution (Domain a) := L.comp (inject D a i)

theorem solves {B : PDE a p q} (hb : SmoothCoefficients (Domain a) B)
    (ht : Represents g h D a B)
    {f : Rows a p q → Paired.Model a.val.dim → ℂ}
    (he : ∀ i : Rows a p q, ∀ φ : RTest a.val.domain,
      L (onGlobal g h D p q (inject D a i φ)) = testPair (f i) φ) :
    SolvesByDuality (Domain a) B (fun i ↦ distributionValue (localized D a L i)) f := by
  intro K hk hc ψ hf hs
  let η : Rows a p q → RTest a.val.domain := fun i ↦
    ⟨ψ i,hf i,hc.of_isClosed_subset (isClosed_tsupport _) (hs i),(hs i).trans hk⟩
  have hs' := run_support B hc.isClosed hs
  let χ : Rows a p q → RTest a.val.domain := fun i ↦
    ⟨runSystem B ψ i,hb.run_test (Domain a).isOpen hk hc hf hs i,
      hc.of_isClosed_subset (isClosed_tsupport _) (hs' i),(hs' i).trans hk⟩
  have H := congrArg L (intertwine g h D a ht hk hc η χ hs hs' fun _ ↦ rfl)
  simp only [assemble,map_sum,he] at H
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) H
  exact distributionValue_test (localized D a L i) (χ i)

theorem regular_probes {f : Rows a p q → Paired.Model a.val.dim → ℂ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Domain a))
    (he : ∀ i : Rows a p q, ∀ φ : RTest a.val.domain,
      L (onGlobal g h D p q (inject D a i φ)) = testPair (f i) φ)
    {y : Paired.Model a.val.dim} (hy : y ∈ Domain a) :
    ANNS.EllipticLocal.RegularAt (localized D a L) y := by
  obtain ⟨B,hB,hell,ht⟩ := exists_pde g h D a p q
  exact regular_of_duality (Domain a).isOpen hy (Subset.refl _) (hell _ hy) hB hf
    (solves g h D a L hB ht he)

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
