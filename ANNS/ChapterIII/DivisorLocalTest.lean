module

public import ANNS.ChapterIII.DivisorSections
public import ANNS.ChapterIII.DivisorOnOpen

/-! # ANNS III.2.65. Reading membership in O(D) at a point using an arbitrary pair -/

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

theorem positive_unit_iff {S : Type} [CommRing S] (u : (FractionRing S)ˣ) :
    (∃ a : S⁰, positive a.property = cl S u) ↔ u.val ∈ Set.range (embed S) := by
  constructor
  · rintro ⟨a,ha⟩
    exact holomorphic_of_positive a.property ha.symm
  rintro ⟨a,ha⟩
  have hn : a ∈ S⁰ := invertible_iff.mp (ha.symm ▸ u.isUnit)
  exact ⟨⟨a,hn⟩,congrArg (cl _) (show unitOf hn = u from Units.ext ha)⟩

def pairUnit (P : Pair R) (x : R.space) : (Q R x)ˣ :=
  fraction (P.regNum x) (P.regDen x)

theorem pair_class {P : Pair R} (hp : P.Presents D) (x : R.space) :
    cl _ (pairUnit P x) = value R x D :=
  (fraction_class (P.regNum x) (P.regDen x)).trans (hp x)

theorem pair_test {P : Pair R} (hp : P.Presents D) :
    Allows D s ↔ ∀ p : U, atPoint R p s * (pairUnit P p.val).val ∈
      Set.range (embed (LocalRing R p.val)) :=
  ⟨fun h p ↦ h p _ (pair_class hp _),
    fun h p _ hu ↦ local_test (v := pairUnit P p.val) (hu.trans (pair_class hp _).symm) (h p)⟩

theorem product_iff (D : Divisor R) (f : (M R ⊤)ˣ) :
    Allows D f.val ↔ Effective (principal R ⊤ f * D) := by
  rw [effective_iff]
  have e (p : (⊤ : Opens R.space)) (u : (Q R p.val)ˣ) (hu : cl _ u = value R p.val D) :
      (∃ a : (LocalRing R p.val)⁰,
        positive a.property = value R p.val (principal R ⊤ f * D)) ↔
        atPoint R p f.val * u.val ∈ Set.range (embed (LocalRing R p.val)) := by
    rw [map_mul,← hu]
    change (∃ a : (LocalRing R p.val)⁰, positive a.property =
      cl _ (atUnit R p f) * cl _ u) ↔ _
    rw [← map_mul]
    exact positive_unit_iff _
  constructor
  · intro h x
    obtain ⟨V,hx,g,hg⟩ := local_equation D x
    have h0 := defines_iff.mp hg ⟨x,hx⟩
    exact (e ⟨x,trivial⟩ (atUnit R (U := V) ⟨x,hx⟩ g) h0).mpr (h _ _ h0)
  exact fun h p u hu ↦ (e p u hu).mp (h p.val)

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
