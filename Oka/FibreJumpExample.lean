module

public import Oka.InfiniteSupportLocus
public import Oka.GrauertProjection
public import Oka.SphereAtlas

/-! A family supported on a section and vertical projective lines over a prescribed analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Remmert CohomologicalDimension
open ProjectiveLine
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable (b : Atlas B) (T : Set Y)


abbrev ambient := Cartesian.product sphere_atlas b
abbrev π (Y : Type) [TopologicalSpace Y] := Cartesian.right Sphere Y
abbrev projection := Cartesian.sndMap sphere_atlas b

def carrier (T : Set Y) := {z : Sphere × Y | z.1 = phi false 0 ∨ z.2 ∈ T}

def sheaf := QuotientSheaf (ambient b) (carrier T)

theorem atlas : Atlas (ambient b) := Cartesian.atlas sphere_atlas b

theorem analytic (hT : AnalyticSubset B T) : AnalyticSubset (ambient b) (carrier T) := by
  have l := analytic_preimage (Cartesian.fstMap sphere_atlas b)
    (sphere_atlas.analytic_finite (finite_singleton (phi false 0)))
  have r := analytic_preimage (projection b) hT
  exact analytic_iff_equations.mpr fun z =>
    (analytic_iff_equations.mp l z).union (analytic_iff_equations.mp r z)

theorem support (hT : AnalyticSubset B T) : moduleSupport (sheaf b T) = carrier T :=
  (quotient_support _ _).trans (analytic b T hT).closed.closure_eq

theorem proper [T2Space Y] [LocallyCompactSpace Y] : ProperSupport (π Y) (sheaf b T) :=
  properSupport_of_proper (proper_snd (K := Sphere) (Y := Y)) _

theorem coherent [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (hT : AnalyticSubset B T) : Coherent (ambient b).R (sheaf b T) :=
  quotient_coherent (atlas b) (analytic b T hT)

theorem singleton (p : Y) (hp : p ∉ T) :
    carrier T ∩ Fiber (π Y) p = {(phi false 0,p)} := by
  ext z
  change ((z.1 = _ ∨ z.2 ∈ T) ∧ z.2 = p) ↔ z = _
  exact ⟨fun h => Prod.ext (h.1.resolve_right (by rw [h.2]; exact hp)) h.2,
    by rintro rfl; exact ⟨Or.inl rfl,rfl⟩⟩

theorem infinite (p : Y) (hp : p ∈ T) : (carrier T ∩ Fiber (π Y) p).Infinite := by
  let u := fun z : ℂ => (phi false z,p)
  have h : Function.Injective u := fun _ _ e => (phi_open false).injective (congrArg Prod.fst e)
  exact (Set.infinite_range_of_injective h).mono
    (by rintro _ ⟨z,rfl⟩; exact ⟨Or.inr hp,rfl⟩)

theorem realize [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (hT : AnalyticSubset B T) :
    {p | 0 < relative (sheaf b T) p (atlas b) (proper b T)} = T := by
  ext p
  rw [mem_ofPred_eq,Nat.pos_iff_ne_zero,ne_eq,relative_zero _ p (atlas b) b (proper b T) (projection b)
    (unthick (ambient b)) (coherent b T hT),support b T hT]
  refine ⟨fun h => Classical.byContradiction fun hp => h ?_,infinite T p⟩
  rw [singleton T p hp]
  exact finite_singleton _
end Oka.Grauert.FibreJump
