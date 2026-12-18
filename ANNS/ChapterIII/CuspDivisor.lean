module

public import ANNS.ChapterIII.CuspPrime
public import ANNS.ChapterIII.CuspImage
public import ANNS.ChapterIII.PrimeSectionDivisor

/-! # ANNS III.2.64. The divisor of the cusp equation has coefficient one -/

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

namespace PlaneCusp

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Coordinate VanishingOrder Atlas
open scoped ENat Weierstrass

open AnalyticGeometry AnalyticGeometry.Along AnalyticGeometry.Principal AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation

abbrev plane := Node.A.object

def equation : Sections plane.space ⊤ := Node.coord 1 ^ 2 - Node.coord 0 ^ 3

abbrev origin : plane.space := (0 : H 2)

theorem germ_equation : Node.center ((Family.ofSection plane equation).germ origin) =
    polynomial := by
  let g := (plane.space.presheaf.germ ⊤ origin trivial).hom
  change Node.center (g ((Node.coord 1 : Sections plane.space ⊤)^2 - Node.coord 0 ^ 3)) = _
  rw [map_sub,map_pow,map_pow,map_sub,map_pow,map_pow]
  exact congrArg₂ (· - ·) (congrArg (· ^ 2) (Node.center_parameter 1))
    (congrArg (· ^ 3) (Node.center_parameter 0))

theorem prime_equation : Prime ((Family.ofSection plane equation).germ origin) :=
  (MulEquiv.prime_iff Node.center).mp (germ_equation.symm ▸ prime)

theorem regular_equation : Regular plane equation := by
  let : PreconnectedSpace plane.space := inferInstanceAs (PreconnectedSpace (H 2))
  exact regular_of_prime Node.A.manifold prime_equation

theorem zero_locus : curve = zerosOf plane equation := by
  ext z
  rw [mem_zerosOf]
  have e (i : Fin 2) : plane.value (U := ⊤) ⟨z,trivial⟩ (Node.coord i) = z i :=
    Atlas.value (Node.coord i) ⟨z,trivial⟩
  change z 1 ^ 2 = z 0 ^ 3 ↔ plane.value (U := ⊤) ⟨z,trivial⟩
    ((Node.coord 1 : Sections plane.space ⊤) ^ 2 - (Node.coord 0 : Sections plane.space ⊤) ^ 3) = 0
  rw [map_sub,map_pow,map_pow,e,e,sub_eq_zero]

def divisorC : PrimeSet plane := ⟨curve,
  zerosOf_prime Node.A.manifold regular_equation curve_irreducible zero_locus⟩

theorem order_origin : pointOrder ((Family.ofSection plane equation).germ origin) = 2 := by
  rw [← pointOrder_equiv Node.center,germ_equation,polynomial_order]

theorem order_curve : ord plane curve equation = 1 :=
  prime_germ_order Node.A.manifold divisorC zero_locus prime_equation

theorem divisor_cusp : Principal.divisor Node.A.manifold (liftUnit regular_equation) =
    single divisorC :=
  divisor_single Node.A.manifold regular_equation divisorC zero_locus prime_equation

end PlaneCusp

end ANNS.ChapterIII.ComplexGeometry
