module

public import ANNS.ChapterIII.ReducedLelong
public import ANNS.ChapterIII.AxisGlobalDivisor

/-! # ANNS III.2.102. A reduced irreducible hypersurface with Lelong number two at its singular point and generic order one -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)
open scoped Weierstrass

open Principal ManifoldExteriorDerivative Plurisubharmonic Plurisubharmonic.Representation

open Plurisubharmonic.LelongNumber
variable {h a C K} {f : Sections R.space ⊤} {q : R.space}

namespace Cusp

open PlaneCusp
open DefiningIdeal Fractions

theorem proper : Lelong.Regular (R := plane) equation :=
  (regular_section Node.A.manifold equation).mp
    (Cartier.ne_of_regular (regular_global regular_equation))

theorem reduced_at_origin :
    (vanishing plane curve).atPoint origin =
      Ideal.span {((Along.Family.ofSection plane equation).germ origin)} := by
  rw [zero_locus,zerosOf,zeros_ideal (example_2_31_i Node.A.manifold)]
  exact ((Ideal.span_singleton_prime prime_equation.ne_zero).mpr prime_equation).radical

theorem singular : origin ∈ singularPart plane curve := by
  have hh := hyper Node.A.manifold divisorC
  rw [parts (show AnalyticSubset plane curve from hh.2.1)]
  constructor
  · change (0:ℂ)^2 = 0^3
    norm_num
  intro hr
  have he := smooth_order hh hr reduced_at_origin
  rw [order_origin] at he
  norm_num at he

theorem prime_divisor :
    Lelong.div Node.A.manifold equation proper = Principal.single divisorC :=
  zeroDivisor_single Node.A.manifold _ _ zero_locus prime_equation

theorem cusp_number :
    Atlas.Potential.currentNumber
      (principal Node.A.manifold Restriction.Axes.surface equation proper) origin = 2 := by
  rw [principal_number (h := Node.A.manifold),order_origin]
  norm_num

theorem singular_example :
    origin ∈ singularPart plane curve ∧
    Lelong.div Node.A.manifold equation proper = Principal.single divisorC ∧
    ord plane curve equation = 1 ∧
    Atlas.Potential.currentNumber
      (principal Node.A.manifold Restriction.Axes.surface equation proper) origin = 2 :=
  ⟨singular,prime_divisor,order_curve,cusp_number⟩

end Cusp

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
