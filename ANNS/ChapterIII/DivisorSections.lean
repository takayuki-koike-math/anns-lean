module

public import ANNS.ChapterIII.CartierEffective

/-! # ANNS III.2.65. The subsheaf O(D) inside meromorphic functions, independent of local equations -/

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

/-- In the fractional-ideal convention, a section is multiplied by a local equation. -/
def Allows (D : Divisor R) (s : M R U) : Prop :=
  ∀ p : U, ∀ u : (Q R p.val)ˣ, cl _ u = value R p.val D →
    atPoint R p s * u.val ∈ Set.range (embed (LocalRing R p.val))

theorem local_test {S : Type} [CommRing S] {u v : (FractionRing S)ˣ} {z : FractionRing S}
    (he : cl S u = cl S v) (hz : z * v.val ∈ Set.range (embed S)) :
    z * u.val ∈ Set.range (embed S) := by
  obtain ⟨a,ha⟩ := class_eq.mp he
  obtain ⟨b,hb⟩ := hz
  have h : v.val * embed S a.val = u.val :=
    congrArg Units.val (show v * unitMap S a = u by rw [ha,mul_div_cancel])
  exact ⟨b * a.val,by rw [map_mul,hb,mul_assoc,h]⟩

theorem allows_iff (hf : Defines D f) :
    Allows D s ↔ Holomorphic (s * f.val) := by
  rw [holomorphic_iff]
  constructor
  · exact fun hs p ↦ hs p (atUnit R p f) (defines_iff.mp hf p)
  intro h p u hu
  exact local_test (v := atUnit R p f) (hu.trans (defines_iff.mp hf p).symm) (h p)

theorem allows_one : Allows D (1 : M R ⊤) ↔ Effective D := by
  rw [effective_iff]
  constructor
  · intro h x
    obtain ⟨V,hx,f,hf⟩ := local_equation D x
    let p : V := ⟨x,hx⟩
    let u := atUnit R p f
    have he : cl _ u = value R x D := defines_iff.mp hf p
    have hh := h ⟨x,trivial⟩ u he
    rw [map_one,one_mul] at hh
    obtain ⟨a,ha⟩ := hh
    have hn : a ∈ (LocalRing R x)⁰ := invertible_iff.mp (ha.symm ▸ u.isUnit)
    exact ⟨⟨a,hn⟩,(congrArg (cl _) (show unitOf hn = u from Units.ext ha)).trans he⟩
  intro h p u hu
  rw [map_one,one_mul]
  obtain ⟨a,ha⟩ := h p.val
  exact holomorphic_of_positive a.property (hu.trans ha.symm)

theorem allows_res (hs : Allows D s) (i : V ≤ U) : Allows D (res i s) :=
  fun p ↦ hs ⟨_,i p.property⟩

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
