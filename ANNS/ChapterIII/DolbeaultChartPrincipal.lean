module

public import ANNS.ChapterIII.DolbeaultChartAdjoint
public import ANNS.ChapterIII.DolbeaultChartSquare

/-! # ANNS III.2.120. Real covectors in the two first-order symbols -/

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

def First.total (S : First Ω r) (ξ : Fin (m*2) → ℂ) : Module.End ℂ (Column Ω r) :=
  ∑ i, ξ i • S.coeff i

theorem total_high (S T : First Ω r) (ξ : Fin (m*2) → ℂ) (u : Column Ω r) :
    ∑ j, ∑ i, (ξ i * ξ j) • S.high T i j u =
      S.total ξ (T.total ξ u) + T.total ξ (S.total ξ u) := by
  simp only [First.total,First.high,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,
    map_smul,smul_smul,Finset.smul_sum,smul_add,Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    rw [mul_comm]

variable {φ : H m → ℝ} {ξ : Fin (m*2) → ℂ}

theorem value_total (hz : z ∈ Ω) (t : Side) (f : H m → ℂ)
    (he : ∀ i, ξ i = fderiv ℝ f z (axisR i)) (u : Column Ω r) :
    value z (∑ i, ξ i • wedge t i u) = principal t f z (value z u) := by
  simp only [map_sum,map_smul,he,value_wedge hz,real_principal]

theorem value_anti (hz : z ∈ Ω) (hd : DifferentiableAt ℝ φ z)
    (he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i))
    (u : Column Ω r) (l : Fin r) :
    value z ((antiFirst Ω r).total ξ u) l =
      symbolPlus .anti (dualSide .anti 1 φ z) (value z u l) := by
  rw [← principal_real .anti hd (value z u) l,← value_total hz _ _ he]
  simp only [First.total,antiFirst,LinearMap.sum_apply,LinearMap.smul_apply]

theorem value_dagger (G : BaseMetric Ω) (Γ : Square Ω r)
    (hz : z ∈ Ω) (hd : DifferentiableAt ℝ φ z)
    (he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i))
    (u : Column Ω r) (l : Fin r) :
    value z ((daggerFirst G Γ).total ξ u) l =
      metricHodge (G.m z) (symbolPlus .hol (dualSide .hol 1 φ z)
        (metricHodge (G.m z) (value z u l))) := by
  have eq : (daggerFirst G Γ).total ξ u =
      stars G r (∑ i, ξ i • wedge .hol i (stars G r u)) := by
    simp only [First.total,daggerFirst,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,map_sum,map_smul]
  rw [eq,stars_value G hz,value_total hz _ _ he,principal_real .hol hd,stars_value G hz]

end LaplaceChart

end DisplayProbe

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
