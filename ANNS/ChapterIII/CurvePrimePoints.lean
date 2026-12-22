module

public import ANNS.ChapterIII.NoPrimeAtPoints
public import ANNS.ChapterIII.PointPrimeDivisor
public import ANNS.ChapterIII.ManifoldDimension

/-! # ANNS III.2, (197). The prime Weil divisors of a smooth curve are precisely its points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Weil Principal
variable (h : IsComplexManifold R) (b : PureDim R 1) (x : R.space)

def point : Component R := by
  refine ⟨{x},Modification.one_analytic (example_2_31_i h) x,
    Cartier.Twist.Multiplicity.point_irreducible R x,?_⟩
  intro y hy
  obtain rfl : y = x := hy
  rw [Codimension.atPoint_eq (Dimension.smooth (b y)) (Modification.point_dimension R y)]

theorem point_eq (P : Component R) (hx : x ∈ P.val) : point h b x = P :=
  prime_eq h (Set.singleton_subset_iff.mpr hx)

include h b in
theorem singleton (P : Component R) (hx : x ∈ P.val) : P.val = {x} :=
  congrArg Subtype.val (point_eq h b x P hx).symm

theorem point_inj : Function.Injective (point h b) :=
  fun a b' e => Set.singleton_injective (show ({a} : Set R.space) = {b'} from congrArg Subtype.val e)

theorem point_surj : Surjective (point h b) := by
  intro P
  obtain ⟨y,hy⟩ := P.nonempty
  exact ⟨y,point_eq h b y P hy⟩

def pointEquiv : R.space ≃ Component R :=
  Equiv.ofBijective (point h b) ⟨point_inj h b,point_surj h b⟩

theorem prime_at_point :
    Prime ((equation h (point h b x)).germ x) := by
  let _ := ((corollary_2_5 h).2 x).2.1
  apply (Ideal.span_singleton_prime (equation_ne h _ x)).mp
  rw [← equation_span]
  change (vanishing R {x}).atPoint x |>.IsPrime
  have he : (vanishing R {x}).atPoint x = IsLocalRing.maximalIdeal (LocalRing R x) :=
    Dimension.point_ideal x
  rw [he]
  infer_instance

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex