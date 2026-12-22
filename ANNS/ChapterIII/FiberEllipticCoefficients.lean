module

public import ANNS.ChapterIII.FiberCoefficientTest
public import ANNS.ChapterIII.FiberSerreTwist

/-! # ANNS III.2.209 and (241). Cohomology vanishes away from multiples of the Picard order, including order zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
variable [CompactSpace X] [ConnectedSpace X]
variable {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
open ANNS.NonnegativeCohomology
open Kazama
variable {R S : ℝ}
include k

omit k [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] in
theorem powerFlat (n : ℤ) :
    SpaceBundle.Flat.definition_2_123 B.object (powerSheaf P u p n) 1 := by
  apply (sheaf_image_iff (R := B.object) (Twist.invertible B (cover P)
    (closed_power (adjust_closed p.closed u) (-n)))).mp
  refine ⟨(-n) • classOf (cover P) a p.closed,?_⟩
  refine (map_zsmul _ _ _).trans ?_
  exact (congrArg (fun c => (-n) • c) p.picard).trans (power_picard P u p n).symm

omit k [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] in
theorem powerZero (n : ℤ) :
    lineClass (powerSheaf P u p n) (Twist.invertible B (cover P)
      (closed_power (adjust_closed p.closed u) (-n))) = 0 ↔
      (addOrderOf (line P) : ℤ) ∣ n := by
  refine (congrArg (fun c => c = 0) (power_picard P u p n)).to_iff.trans ?_
  rw [neg_smul,neg_eq_zero,addOrderOf_dvd_iff_zsmul_eq_zero]

theorem powerDimension (n : ℤ) :
    Module.Finite ℂ (Serre.Group B (powerSheaf P u p n) 1) ∧
    (Module.finrank ℂ (Serre.Group B (powerSheaf P u p n) 1) = 0 ∨
      Module.finrank ℂ (Serre.Group B (powerSheaf P u p n) 1) = 1) ∧
    (Module.finrank ℂ (Serre.Group B (powerSheaf P u p n) 1) = 1 ↔
      (addOrderOf (line P) : ℤ) ∣ n) := by
  have Q := Elliptic.dimension b (Twist.invertible B (cover P)
    (closed_power (adjust_closed p.closed u) (-n))) k (powerFlat P u p n)
  exact ⟨Q.1,Q.2.1,Q.2.2.trans (powerZero P u p n)⟩

theorem off_order (n : ℤ) (hn : ¬ (addOrderOf (line P) : ℤ) ∣ n) :
    Subsingleton (target P u p n) := by
  apply Elliptic.vanishing b (Twist.invertible B (cover P)
    (closed_power (adjust_closed p.closed u) (-n))) k (powerFlat P u p n)
  exact fun e => hn ((powerZero P u p n).mp e)

theorem equation_241 (ht : ¬ IsOfFinAddOrder (line P)) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton (target P u p n) :=
  off_order P u p k n (by rw [addOrderOf_eq_zero_iff.mpr ht, Nat.cast_zero,zero_dvd_iff];exact hn)

theorem coeff_periodic (hm : 0 < m) (e : addOrderOf (line P) = m)
    (t : Trivializes P u m) (x y : HOne P A) :
    x = y ↔ ∀ n : ℤ, (m : ℤ) ∣ n →
      coeff P u h r p l x n = coeff P u h r p l y n := by
  rw [coeff_ext P u h r p l (periodic_test P u h r p hm e t)]
  refine ⟨fun z n _ => z n,fun z n => ?_⟩
  by_cases hn : (m : ℤ) ∣ n
  · exact z n hn
  exact (off_order P u p k n (by rwa [e])).elim _ _

theorem first_periodic (hm : 0 < m) (e : addOrderOf (line P) = m)
    (t : Trivializes P u m)
    (f : Overlap.Cocycle B (adjust a u) A F) (g : Overlap.Cocycle B (adjust a u) A G) :
    firstClass P u h r p f = firstClass P u h r p g ↔ ∀ n : ℤ, (m : ℤ) ∣ n →
      coeffClass P u r p f n = coeffClass P u r p g n := by
  rw [first_iff P u h r p f g (periodic_test P u h r p hm e t)]
  refine ⟨fun z n _ => z n,fun z n => ?_⟩
  by_cases hn : (m : ℤ) ∣ n
  · exact z n hn
  exact (off_order P u p k n (by rwa [e])).elim _ _

end ANNS.ChapterIII.FiberExpansion.Line

