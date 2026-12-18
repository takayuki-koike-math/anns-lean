module

public import ANNS.ChapterIII.CrossingFactorization

/-! # ANNS III.2.69. A radical identity determines the unit-times-monomial equation and the positive multiplicities. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

variable {S ι : Type} [CommRing S] [IsDomain S] {p : ι → S} {f : S}

open scoped Classical

def orders (p : ι → S) (f : S) (i : ι) := (emultiplicity (p i) f).toNat

theorem factorization [DecompositionMonoid S] (hp : ∀ i, Prime (p i))
    (hne : ∀ i j, i ≠ j → ¬ p i ∣ p j) (s : Finset ι)
    (h : (Ideal.span {f}).radical = (Ideal.span {∏ j ∈ s, p j}).radical) :
    (∀ i ∈ s, 0 < orders p f i) ∧
    Associated f (∏ i ∈ s, p i ^ orders p f i) := by
  have h1 : (∏ i ∈ s, p i) ∈ (Ideal.span {f}).radical := by
    rw [h];exact Ideal.le_radical (Ideal.subset_span (mem_singleton _))
  obtain ⟨n,hn⟩ := h1
  obtain ⟨α,ha⟩ := split_product hp s n (Ideal.mem_span_singleton.mp hn)
  have he (i : ι) (hi : i ∈ s) : emultiplicity (p i) f = (α i : ℕ∞) :=
    (emult_associated _ ha).trans (exponent_product hp hne s α i hi)
  have ho (i : ι) (hi : i ∈ s) : orders p f i = α i := by
    rw [orders,he i hi,ENat.toNat_natCast]
  refine ⟨?_,ha.trans (Associated.of_eq ?_)⟩
  case refine_2 => exact Finset.prod_congr rfl (fun i hi ↦ congrArg (p i ^ ·) (ho i hi).symm)
  intro i hi
  rw [ho i hi,Nat.pos_iff_ne_zero]
  intro e
  have h2 : f ∈ (Ideal.span {∏ j ∈ s, p j}).radical := by
    rw [← h];exact Ideal.le_radical (Ideal.subset_span (mem_singleton _))
  obtain ⟨m,hm⟩ := h2
  have hd : p i ∣ f := (hp i).dvd_of_dvd_pow ((Finset.dvd_prod_of_mem p hi).trans
    (Ideal.mem_span_singleton.mp hm))
  exact emultiplicity_eq_zero.mp (by rw [he i hi,e,Nat.cast_zero]) hd

theorem orders_unique (hp : ∀ i, Prime (p i))
    (hne : ∀ i j, i ≠ j → ¬ p i ∣ p j) (s : Finset ι) (α : ι → ℕ)
    (ha : Associated f (∏ i ∈ s, p i ^ α i)) (i : ι) (hi : i ∈ s) :
    orders p f i = α i := by
  rw [orders,emult_associated _ ha,exponent_product hp hne s α i hi,ENat.toNat_natCast]

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
