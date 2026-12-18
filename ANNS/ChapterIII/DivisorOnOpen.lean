module

public import ANNS.ChapterIII.EquationRestriction
public import ANNS.ChapterIII.PrincipalQuotient

/-! # ANNS III.2.64. The homomorphism on an arbitrary open subset and the identification of its kernel -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

open Fractions
open scoped nonZeroDivisors

attribute [local instance] OpenLift.incl_open

abbrev inside (R : LocRingSpC) (U : Opens R.space) : (M R U)ˣ →* (M (R.restrict U) ⊤)ˣ :=
  pullUnit (LocRingSpC.inclusion R U) (O := U) (fun p : U ↦ p.property)

def divisorOn (h : IsComplexManifold R) (f : (M R U)ˣ) : Weil.Divisor (R.restrict U) :=
  divisor (example_2_3_open h U) (inside R U f)

def restrictTo (h : IsComplexManifold R) (U : Opens R.space) :
    Weil.Divisor R →+ Weil.Divisor (R.restrict U) :=
  Weil.restrict (LocRingSpC.inclusion R U) (example_2_31_i (example_2_3_open h U))

theorem divisorOn_mul (h : IsComplexManifold R) (f g : (M R U)ˣ) :
    divisorOn h (f*g) = divisorOn h f + divisorOn h g := by
  rw [divisorOn,map_mul,divisor_mul]; rfl

theorem divisorOn_div (h : IsComplexManifold R) (f g : (M R U)ˣ) :
    divisorOn h (f/g) = divisorOn h f - divisorOn h g := by
  rw [divisorOn,map_div,divisor_div]; rfl

theorem divisorOn_effective (h : IsComplexManifold R) (f : (M R U)ˣ) :
    Weil.Effective (divisorOn h f) ↔ Holomorphic f.val := by
  rw [divisorOn,no_poles,holomorphic_iff f.val]
  exact holomorphic_pull (LocRingSpC.inclusion R U) (O := U) (fun p : U ↦ p.property) f.val

theorem divisorOn_iff (h : IsComplexManifold R) (f : (M R U)ˣ) (D : Cartier.Divisor R) :
    divisorOn h f = restrictTo h U (Cartier.toWeil h D) ↔ Cartier.Defines D f := by
  rw [eq_comm,Cartier.defines_iff]
  exact (restrict_criterion (LocRingSpC.inclusion R U) (O := U) (fun p : U ↦ p.property)
    (example_2_3_open h U) h D f).trans (forall_congr' fun _ ↦ eq_comm)

theorem divisorOn_ker (h : IsComplexManifold R) (f : (M R U)ˣ) :
    divisorOn h f = 0 ↔ f ∈ (holUnits R U).range := by
  have he := divisorOn_iff h f 1
  rw [Cartier.toWeil_one,map_zero,Cartier.Defines,map_one] at he
  rw [he,← Cartier.kernel,MonoidHom.mem_ker]

theorem divisorOn_eq (h : IsComplexManifold R) (f g : (M R U)ˣ) :
    divisorOn h f = divisorOn h g ↔ f/g ∈ (holUnits R U).range := by
  rw [← divisorOn_ker h,divisorOn_div,sub_eq_zero]

theorem divisorOn_global (h : IsComplexManifold R) (U : Opens R.space) (f : (M R ⊤)ˣ) :
    divisorOn h (resUnit (show U ≤ ⊤ from le_top) f) = restrictTo h U (divisor h f) :=
  (divisorOn_iff h _ (Cartier.principal R ⊤ f)).mpr rfl

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
