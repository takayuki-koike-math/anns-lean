module

public import ANNSUedaBridge.PolynomialGerm
public import ANNSUedaBridge.PolynomialStableMaps

/-! # ANNS IV.3.7. Stable TVS isomorphisms for the analytic and infinitesimal sheaves -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

open Powers
variable {n m : ℕ}
open scoped DirectSum

/-- IV.3.7 in degree one. Both homeomorphisms are specified on elements.
The first reads the coefficients, the second takes their polynomial class
on the infinitesimal neighborhood. -/
theorem proposition_3_7 :
    let _ := charted P b
    let _ := manifold P b
    let _ := Families.natural (center V)
    FiniteDimensional ℂ (convergent (center V)).HOne →
      ∀ᶠ N in atTop,
        ∃ e : (convergent (center V)).HOne ≃L[ℂ] Partial P u p N,
        (∀ (i : ℕ) (x : HOne P (stageDisc i)) (k : Fin (N+1)),
          e (cohomology P b h l (germ P i x)) k = Line.coeff P u h (radial i) p l x k.val) ∧
        (∀ x, e.symm x = cohomology P b h l (∑ i : Fin (N+1),insertClass P u h p l i.val (x i))) ∧
        (∀ y, partsTVS P b h l u p N (e y) = linearRestriction (center V) N y) := by
  let _ := charted P b
  let _ := manifold P b
  let _ := Families.natural (center V)
  dsimp only
  intro f
  let _ := (finite_at_center P b h l).mp f
  filter_upwards [stabilization P b h l u p] with N hN
  let d := cohomology P b h l
  let s := stable P b h l u p N hN
  refine ⟨d.symm.trans s,?_,?_,?_⟩
  · intro i x k
    change s (d.symm (d (germ P i x))) k = _
    rw [d.symm_apply_apply]
    exact stable_apply P b h l u p N hN i x k
  · intro x
    exact congrArg d (stable_inverse P b h l u p N hN x)
  · intro y
    exact (stable_jet P b h l u p N hN (d.symm y)).trans
      (congrArg (linearRestriction (center V) N) (d.apply_symm_apply y))

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
