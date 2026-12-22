module

public import ANNSUedaBridge.EllipticTruncation
public import ANNSUedaBridge.TorsionJets

/-! # ANNS IV.3.4. Precisely the multiples of the order contribute -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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

variable [ConnectedSpace X] (k : Elliptic.CanonicalZero b)
variable (v : BaseBasis P l) {m : ℕ} (hm : 0 < m) (t : Trivializes P u m)
    (ord : addOrderOf (line P) = m)

include p in
theorem periodic_jet (μ : ℕ) (x : Germ P) :
    let _ := charted P b
    let _ := manifold P b
    truncate P b h l μ x = 0 ↔ block P u l v hm t h ord k μ x = 0 := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨i,y,rfl⟩ := generate P x
  have at_order (n : Fin (μ/m+1)) :
      block P u l v hm t h ord k μ (germ P i y) n = 0 ↔
      Line.coeff P u h (radial i) p l y (m*n.val : ℕ) = 0 := by
    rw [block_apply P u h p l, map_eq_zero_iff _ v.basis.injective, baseCoeff_zero, Nat.cast_mul]
  refine (truncate_iff P b h l u p μ i y).trans ?_
  constructor
  · intro e
    funext n
    exact (at_order n).mpr (e _ ((PowerGerm.retained hm μ n.val).mp n.isLt))
  intro e n hμ
  by_cases a : m ∣ n
  · obtain ⟨j,rfl⟩ := a
    let z : Fin (μ/m+1) := ⟨j,(PowerGerm.retained hm μ j).mpr hμ⟩
    exact (at_order z).mp (congrFun e z)
  exact (off_order P u p k n (by rw [ord];exact_mod_cast a)).elim _ _

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
