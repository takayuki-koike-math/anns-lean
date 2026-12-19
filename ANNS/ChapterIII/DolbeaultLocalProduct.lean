module

public import ANNS.ChapterIII.DolbeaultPairRegularity

/-! # ANNS III.2.120. Multiplying smooth local data by a compact cutoff -/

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
open AnalyticGeometry.Integration.Restriction
open scoped ComplexConjugate
variable {y : Paired.Model a.val.dim}

omit [T2Space X]

section
variable {Ω : Opens (H m)} (τ : RTest Ω) {s : Paired.Model m → ℂ}

theorem testMul_support (s : Paired.Model m → ℂ) :
    tsupport (fun y ↦ τ y * s y) ⊆ tsupport τ :=
  closure_mono fun _ hy he ↦ hy (by simp [he])

def testMul (hs : ContDiffOn ℝ ∞ s (realDomain Ω)) : RTest Ω :=
  let e := compact_multiplier (realDomain Ω).isOpen τ.contDiff τ.hasCompactSupport
    τ.tsupport_subset hs
  ⟨fun y ↦ τ y * s y,e.1,e.2,(testMul_support τ s).trans τ.tsupport_subset⟩

def barTest (τ : RTest Ω) : RTest Ω :=
  ⟨fun y ↦ conj (τ y),Complex.conjCLE.contDiff.comp τ.contDiff,
    τ.hasCompactSupport.comp_left (g := conj) (map_zero _),
    (show tsupport (fun y ↦ conj (τ y)) ⊆ tsupport τ from
      closure_mono fun _ hy he ↦ hy (by simp [he])).trans τ.tsupport_subset⟩

theorem barTest_support : tsupport (barTest τ) ⊆ tsupport τ :=
  closure_mono fun _ hy he ↦ hy (by simp [barTest,he])

end

variable (τ : RTest a.val.domain) (u : D.Global p q)
    (f : Data a p q) (hf : ∀ i, ContDiff ℝ ∞ (f i))

def input (i : Rows a p q) := testMul τ (components_smooth D a u i)

def output (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : Rows a p q) :=
  testMul (barTest τ) (solve_smooth g h a f (fun j ↦ (hf j).contDiffOn) i)

theorem input_support (i : Rows a p q) : tsupport (input D a τ u i) ⊆ tsupport τ :=
  testMul_support τ _

theorem output_support (i : Rows a p q) : tsupport (output g h a τ f hf i) ⊆ tsupport τ :=
  (testMul_support (barTest τ) _).trans (barTest_support τ)

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
