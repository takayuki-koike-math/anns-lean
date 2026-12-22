module

public import ANNS.ChapterIII.DolbeaultProbeExpansion

/-! # ANNS III.2.120. One and the same local system for all test vectors and points -/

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
abbrev PDE (a : P.Inside ⊤) (p q : ℕ) := System a.val.dim r p q

def Represents (B : PDE a p q) : Prop :=
  ∀ ψ : Rows a p q → RTest a.val.domain, ∀ i : Rows a p q,
    EqOn (runSystem B (fun j ↦ ⇑(ψ j)) i)
      (fun y ↦ detect D a i y (onGlobal g h D p q (assemble D a ψ))) (Domain a)

theorem exists_pde (p q : ℕ) :
    ∃ B : PDE a p q, SmoothCoefficients (Domain a) B ∧
      (∀ y ∈ Domain a, EllipticAt B y) ∧ Represents g h D a B := by
  obtain ⟨B,hB,he,ht⟩ := elliptic_system (a.val.baseMetric g) (h.Γ a.val) p q
  refine ⟨B,hB,he,?_⟩
  intro ψ i y hy
  rw [ht (fun j ↦ ⇑(ψ j)) (fun j ↦ (ψ j).contDiff) i hy]
  simp only [assemble,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = entryR i (columnAt D a (onGlobal g h D p q (inject D a j (ψ j)))) y
  rw [onGlobal_column,inject_column,effect_apply]

theorem intertwine {B : PDE a p q} (ht : Represents g h D a B)
    {L : Set (Paired.Model a.val.dim)} (hl : L ⊆ Domain a) (hc : IsCompact L)
    (ψ χ : Rows a p q → RTest a.val.domain)
    (hs : ∀ i, tsupport (ψ i) ⊆ L) (hs' : ∀ i, tsupport (χ i) ⊆ L)
    (he : ∀ i, ⇑(χ i) = runSystem B (fun j ↦ ⇑(ψ j)) i) :
    assemble D a χ = onGlobal g h D p q (assemble D a ψ) := by
  refine display_ext D a (carriage_sub a hl) (assemble_support D a χ hs')
    (onGlobal_supported g h D (carriage_compact a hl hc).isClosed (assemble_support D a ψ hs)) ?_
  intro i y hy
  dsimp only
  rw [detect_assemble D a χ hy,he i]
  exact ht ψ i hy

end DisplayProbe.LaplaceChart

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
