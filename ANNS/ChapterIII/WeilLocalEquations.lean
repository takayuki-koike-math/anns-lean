module

public import ANNS.ChapterIII.DivisorOnOpen

/-! # ANNS III.2.64. Meromorphic defining equations for every Weil divisor and holomorphic ones for effective divisors -/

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

theorem equation_iff (h : IsComplexManifold R) (L : Weil.Divisor R) (f : (M R U)ˣ) :
    divisorOn h f = restrictTo h U L ↔ Cartier.Defines (Cartier.ofWeil h L) f := by
  simpa only [Cartier.toWeil_ofWeil] using (divisorOn_iff h f (Cartier.ofWeil h L))

theorem local_meromorphic (h : IsComplexManifold R) (L : Weil.Divisor R) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ f : (M R U)ˣ, divisorOn h f = restrictTo h U L := by
  obtain ⟨U,hx,f,he⟩ := Cartier.local_equation (Cartier.ofWeil h L) x
  exact ⟨U,hx,f,(equation_iff h L f).mpr he⟩

theorem local_holomorphic (h : IsComplexManifold R) {L : Weil.Divisor R} (hl : Weil.Effective L)
    (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ (a : Sections R.space U) (ha : Regular R a),
      divisorOn h (liftUnit ha) = restrictTo h U L := by
  have he : Cartier.Effective (Cartier.ofWeil h L) :=
    (Cartier.effective_compare h _).mpr (by rw [Cartier.toWeil_ofWeil];exact hl)
  obtain ⟨U,hx,a,ha,hf⟩ := he x
  exact ⟨U,hx,a,ha,(equation_iff _ _ _).mpr hf⟩

theorem overlap_unit (h : IsComplexManifold R) (L : Weil.Divisor R)
    {f : (M R U)ˣ} {g : (M R V)ˣ}
    (hf : divisorOn h f = restrictTo h U L) (hg : divisorOn h g = restrictTo h V L)
    (i : W ≤ U) (j : W ≤ V) :
    ∃! a : (Sections R.space W)ˣ, holUnits R W a = resUnit i f / resUnit j g :=
  ((equation_iff h L f).mp hf).overlap ((equation_iff h L g).mp hg) i j

theorem local_quotient (h : IsComplexManifold R) (L : Weil.Divisor R) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ (a b : Sections R.space U) (ha : Regular R a)
      (hb : Regular R b), (∀ y : U, IsRelPrime (germAt R y.property a) (germAt R y.property b)) ∧
        divisorOn h (liftUnit ha) - divisorOn h (liftUnit hb) = restrictTo h U L := by
  obtain ⟨U,hx,f,hf⟩ := local_meromorphic h L x
  obtain ⟨V,hv,i,a,b,he⟩ := local_reduced h f ⟨x,hx⟩
  have ha : Regular R a := fun p ↦ (he p).left
  have hb : Regular R b := fun p ↦ (he p).right
  have hq : resUnit i f = liftUnit ha / liftUnit hb := by
    apply unit_ext
    intro p
    rw [atUnit_res,map_div,at_lift,at_lift]
    exact (he p).eq
  refine ⟨V,hv,a,b,ha,hb,fun p ↦ (he p).coprime,?_⟩
  rw [← divisorOn_div,← hq,equation_iff]
  exact ((equation_iff _ _ _).mp hf).res i

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
