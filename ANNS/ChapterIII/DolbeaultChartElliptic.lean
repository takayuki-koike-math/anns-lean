module

public import ANNS.ChapterIII.DolbeaultChartExpression

/-! # ANNS III.2.120. An elliptic PDE in the exact coefficient type of I.8.31 -/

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

namespace DisplayProbe

open TensorProduct


open scoped SchwartzMap
open Friedrichs LineDeriv
variable {a : P.Inside ⊤}

namespace LaplaceChart
open Wirtinger Paired
variable {Ω : Opens (H m)} {z : H m} {i j : Fin (m*2)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open ANNS.EllipticLocal ANNS.CoordinatePDE ANNS.SmoothPartials ANNS.SmoothFields
open LocalDolbeault
set_option backward.defeqAttrib.useBackward true

abbrev System (m r p q : ℕ) := Coefficients (m*2) (Fintype.card (Slot m r p q)) 2

theorem elliptic_system (G : BaseMetric Ω) (Γ : Square Ω r) (p q : ℕ) :
    ∃ B : System m r p q, SmoothCoefficients (realDomain Ω) B ∧
      (∀ y ∈ realDomain Ω, EllipticAt B y) ∧
      ∀ ψ : RSlot m r p q → Model m → ℂ, (∀ b, ContDiff ℝ ∞ (ψ b)) → ∀ l,
        EqOn (runSystem B ψ l) (fun y ↦ ∑ b, effect l (daggerFirst G Γ)
          (antiFirst Ω r) (basis Ω b) (ψ b) y) (realDomain Ω) := by
  let S := daggerFirst G Γ
  let T := antiFirst Ω r
  obtain ⟨B,hB,hr,hs⟩ := realize_entries
    (fun l b : RSlot m r p q ↦ effect l S T (basis Ω b))
    (fun y ξ l b ↦ headValue l S T (basis Ω b) y ξ)
    (fun l b ↦ is_expression _ _ _ _)
  refine ⟨B,hB,?_,hr⟩
  intro y hy ξ hξ
  obtain ⟨c,hc,he⟩ := head_scalar (p := p) (q := q) G Γ hy hξ
  have eq (v : RSlot m r p q → ℂ) (l : RSlot m r p q) :
      ANNS.CoordinatePDE.symbol B y (realCovector ξ) v l = -(c:ℂ) * v l := by
    rw [ANNS.CoordinatePDE.symbol,Matrix.toLin'_apply,hs y hy ξ]
    simp [S,T,mulVec,dotProduct,he]
  intro u v huv
  funext l
  apply mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc.ne'))
  rw [← eq,← eq,huv]

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
