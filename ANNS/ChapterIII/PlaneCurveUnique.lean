module

public import ANNS.ChapterIII.PlaneCurveIntersection

/-! # ANNS Exercise III.3. Uniqueness of the irreducible component -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

namespace Equation
variable (f : Equation d)

abbrev Nonsingular : Prop := f.locus ⊆ Reduction.regularPart R f.locus

theorem hypersurface : Codimension.Hypersurface R f.locus :=
  f.support ▸ Crossings.support_hypersurface manifold f.weil_effective

theorem exists_prime (hd : 1 ≤ d) : ∃ P, f.weil.val P ≠ 0 := by
  by_contra! hn
  have hz : cycle f.weil = 0 := Subtype.ext (Weil.ext hn)
  have e := f.degree_eq
  rw [hz,map_zero,AddMonoidHom.zero_apply] at e
  omega

variable {P Q : Component R}

theorem sub (hp : f.weil.val P ≠ 0) : P.val ⊆ f.locus :=
  fun _ hx => f.support.le ⟨P,hp,hx⟩

theorem smooth (h : f.Nonsingular) (hp : f.weil.val P ≠ 0) : Smooth P :=
  fun _ hx => smooth_prime f.hypersurface (h (f.sub hp hx)) (f.sub hp) hx

theorem unique (h : f.Nonsingular) (hp : f.weil.val P ≠ 0) (hq : f.weil.val Q ≠ 0) :
    P = Q := by
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp
    (meet_primes P Q (f.smooth h hp) (f.smooth h hq))
  exact Intersection.unique_prime f.hypersurface (h (f.sub hp hx)) (f.sub hp) hx (f.sub hq) hy

theorem single_eq (h : f.Nonsingular) (hr : Intersection.Reduced f.weil)
    (hp : f.weil.val P ≠ 0) : f.weil = single P := by
  apply Weil.ext
  intro Q
  rw [single_apply]
  split
  next he => subst Q; exact hr P hp
  next he => exact by_contra fun hn => he (f.unique h hn hp)

theorem locus_eq (h : f.Nonsingular) (hp : f.weil.val P ≠ 0) : f.locus = P.val := by
  refine Set.Subset.antisymm ?_ (f.sub hp)
  intro x hx
  obtain ⟨Q,hq,hy⟩ := f.support.ge hx
  rwa [f.unique h hp hq]

theorem connected (hd : 1 ≤ d) (h : f.Nonsingular) : IsConnected f.locus := by
  obtain ⟨P,hp⟩ := f.exists_prime hd
  rw [f.locus_eq h hp,← Set.Subset.antisymm (SmoothLocus.regularPart_sub P.property.1)
    (f.smooth h hp)]
  exact regular_connected (example_2_31_i manifold) P.property.1 P.property.2.1

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
