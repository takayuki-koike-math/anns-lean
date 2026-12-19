module

public import ANNS.ChapterIII.TransverseLineOrder

/-! # ANNS III.2.99. At an ordinary order point all contributing prime components coincide -/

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

open Principal

variable {F : Along.Family R} {P Q : Component R}

include h in
theorem exponent_cast (hf : NonvanishingGerms F) (P : Component R) :
    exponent P.val F = ((exponent P.val F).toNat : ℕ∞) :=
  (ENat.natCast_toNat (exponent_finite h hf P)).symm

include h in
theorem unique_prime (hf : NonvanishingGerms F)
    {k : ℕ} (hx : x ∈ P.val \ exceptional P.val F k)
    (hy : x ∈ Q.val) (hq : amount F Q ≠ 0) : Q = P := by
  obtain ⟨v,hv,hl⟩ := exists_local_prime h (P := Q) hy
  have ho := (exponent_nonzero (hyper h Q)).mpr ((amount_ne h hf Q).mp hq)
  rw [← prime_order (hyper h Q) Q.property.2.1 F hy hv hl] at ho
  have hd : v ∣ F.germ x := Classical.byContradiction fun hn ↦ ho (emultiplicity_eq_zero.mpr hn)
  apply local_unique h hv hl
  apply (lies_iff h P v).mpr
  exact hv.dvd_of_dvd_pow (hd.trans (general_factor (hyper h P) hx (equation_span h P x)).dvd)

def Ordinary (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (q : R.space) (L : H n →L[ℂ] H p) (F : Along.Family R) (P : Component R) (x : R.space) : Prop :=
  x ∈ regularPart R P.val ∧ x ∉ exceptional P.val F (exponent P.val F).toNat ∧
    Transverse h a q L P.val x

variable {h a} {q : R.space} {L : H n →L[ℂ] H p}

theorem Ordinary.member (hr : Ordinary h a q L F P x) : x ∈ P.val :=
  SmoothLocus.regularPart_sub P.property.1 hr.1

theorem Ordinary.only (hr : Ordinary h a q L F P x) (hf : NonvanishingGerms F)
    (hy : x ∈ Q.val) (hq : amount F Q ≠ 0) : Q = P :=
  unique_prime h hf ⟨hr.member,hr.2.1⟩ hy hq

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
