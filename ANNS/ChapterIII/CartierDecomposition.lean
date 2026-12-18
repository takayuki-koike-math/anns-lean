module

public import ANNS.ChapterIII.CartierEffective

/-! # ANNS III.2.67. Global zero and pole families for a locally meromorphic class on a manifold -/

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

open Principal Along

structure Pair (R : LocRingSpC) where
  num : Family R
  den : Family R
  regNum : ∀ x, num.germ x ∈ (LocalRing R x)⁰
  regDen : ∀ x, den.germ x ∈ (LocalRing R x)⁰

def Pair.classAt (P : Pair R) (x : R.space) : Fiber R x :=
  positive (P.regNum x) / positive (P.regDen x)

def Pair.Presents (P : Pair R) (D : Divisor R) : Prop := ∀ x, P.classAt x = value R x D

theorem local_pair (h : IsComplexManifold R) (D : Divisor R) (x : R.space) :
    ∃ u : (Q R x)ˣ, ∃ a b, ReducedPair u a b ∧ cl _ u = value R x D := by
  obtain ⟨_,hd,hu⟩ := (corollary_2_5 h).2 x
  obtain ⟨u,he⟩ := QuotientGroup.mk'_surjective (unitMap (LocalRing R x)).range (value R x D)
  obtain ⟨a,b,hp⟩ := exists_pair u
  exact ⟨u,a,b,hp,he⟩

theorem decompose (h : IsComplexManifold R) (D : Divisor R) :
    ∃ P : Pair R, P.Presents D ∧ ∀ x, IsRelPrime (P.num.germ x) (P.den.germ x) := by
  choose u a b hr he using local_pair h D
  have hl (x : R.space) : ∃ (V : Opens R.space), x ∈ V ∧ ∃ s t : Sections R.space V,
      (∀ p : V, Associated (a p.val) (germAt R p.property s)) ∧
      ∀ p : V, Associated (b p.val) (germAt R p.property t) := by
    obtain ⟨U,hx,f,hf⟩ := local_equation D x
    obtain ⟨V,hv,i,s,t,hs⟩ := local_reduced h f ⟨x,hx⟩
    refine ⟨V,hv,s,t,?_⟩
    have e (p : V) := by
      obtain ⟨_,hd,hu⟩ := (corollary_2_5 h).2 p.val
      exact reduced_compare (hr p.val) (hs p)
        ((he p.val).trans (defines_iff.mp hf ⟨p.val,i p.property⟩).symm)
    exact ⟨fun p ↦ (e p).1,fun p ↦ (e p).2⟩
  choose V hv s t hs ht using hl
  let F : Family R := ⟨a,fun x ↦ ⟨V x,hv x,s x,hs x⟩⟩
  let G : Family R := ⟨b,fun x ↦ ⟨V x,hv x,t x,ht x⟩⟩
  let P : Pair R := ⟨F,G,fun x ↦ (hr x).left,fun x ↦ (hr x).right⟩
  refine ⟨P,fun x ↦ ?_,fun x ↦ (hr x).coprime⟩
  exact (fraction_class (hr x).left (hr x).right).symm.trans
    ((congrArg (cl _) (hr x).eq.symm).trans (he x))

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
