module

public import ANNS.ChapterIII.DivisorCanonicalZeros
public import ANNS.ChapterIII.IdealGenerators
public import ANNS.ChapterIII.ClosedComplexSpace

/-! # ANNS III.2.65. The locally principal ideal and the closed complex subspace defined by an effective Cartier divisor -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open Along

theorem span_eq {S : Type} [CommRing S] {a b : S} (h : Associated a b) :
    Ideal.span {a} = Ideal.span {b} :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr h.dvd)

def ideal (hD : Effective D) : DefiningIdeal R :=
  conditions (fun x ↦ Ideal.span {(zeroFamily hD).germ x})

theorem ideal_stalk (hD : Effective D) (x : R.space) :
    (ideal hD).atPoint x = Ideal.span {(zeroFamily hD).germ x} := by
  refine le_antisymm (condition_le _ _) ?_
  obtain ⟨V,hx,a,ha⟩ := (zeroFamily hD).local_eq x
  rw [span_eq (ha ⟨x,hx⟩)]
  apply Ideal.span_le.mpr
  apply Set.singleton_subset_iff.mpr
  apply (ideal hD).germ_mem hx
  intro y hy
  exact Ideal.mem_span_singleton.mpr (ha ⟨y,hy⟩).dvd

theorem ideal_equation (hD : Effective D) {a : Sections R.space U}
    (ha : Regular R a) (hf : Defines D (liftUnit ha)) (p : U) :
    (ideal hD).atPoint p.val = Ideal.span {germAt R p.property a} := by
  rw [ideal_stalk]
  apply span_eq
  apply (same_positive (zero_regular hD _) (ha p)).mp
  have e := defines_iff.mp hf p
  change cl _ (atUnit R p (liftUnit ha)) = _ at e
  rw [at_lift] at e
  exact (effective_at hD p.val).choose_spec.trans e.symm

theorem ideal_finite (hD : Effective D) : LocallyFinitelyGenerated (ideal hD).asModule := by
  apply ((ideal hD).finite_iff).mpr
  intro x
  obtain ⟨V,hx,a,ha,hf⟩ := hD x
  refine ⟨V,hx,1,fun _ ↦ a,fun y hy ↦ ?_⟩
  rw [ideal_equation hD ha hf ⟨y,hy⟩,generatedAt,Set.range_const]

theorem ideal_coherent (h : IsComplexSpace R) (hD : Effective D) : (ideal hD).IsCoherent :=
  h.coherent.sub (ideal hD).sub.ι (ideal_finite hD)

theorem ideal_space (h : IsComplexSpace R) (hD : Effective D) :
    IsComplexSpace (ideal hD).object :=
  (proposition_2_36_ii h (ideal hD) (ideal_coherent h hD)).1

theorem ideal_support (hD : Effective D) : (ideal hD).support = zeros (zeroFamily hD) := by
  ext x
  rw [DefiningIdeal.mem_support,ideal_stalk,Ne,Ideal.span_singleton_eq_top]
  rfl

theorem support_weil (h : IsComplexManifold R) (hD : Effective D) :
    (ideal hD).support = Weil.support (toWeil h D) := by
  rw [← zero_weil h hD,Principal.support,ideal_support]

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
