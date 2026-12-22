module

public import ANNS.ChapterIII.FiberSectionExpansion

/-! # ANNS III.2.205. Constants in the non-torsion case and support on the order lattice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

def Normalized (a : Edges U Torus) (m : ℕ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → transition a i j x ^ m = 1

variable {m : ℕ}

theorem Normalized.power (q : Normalized a m) (e : (m:ℤ) ∣ n)
    (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) : transition a i j x ^ n = 1 := by
  obtain ⟨k,rfl⟩ := e
  rw [zpow_mul,zpow_natCast,q i j x hi hj,one_zpow]

variable [CompactSpace X] [ConnectedSpace X]

theorem Section.support (h : Section B a A s) (p : Radial A)
    (hu : iSup U = ⊤) (ha : Closed a) (hm : addOrderOf (classOf hu a ha) = m)
    (hn : ¬(m:ℤ) ∣ n) : ∀ i x, x ∈ U i → terms A s n i x = 0 := by
  apply h.vanish p hu ha
  rwa [Ne,← addOrderOf_dvd_iff_zsmul_eq_zero,hm]

theorem Section.nontorsion (h : Section B a A s) (p : Radial A) (hu : iSup U = ⊤)
    (ha : Closed a) (hn : ¬ IsOfFinAddOrder (classOf hu a ha)) :
    ∃ c, ∀ i x, x ∈ U i → ∀ w ∈ A, s i x w = c := by
  obtain ⟨c,hc⟩ := h.central p hu
  refine ⟨c,?_⟩
  intro i x hi w hw
  have v : ∀ k : ℤ, k ≠ 0 → terms A s k i x * w^k = 0 := by
    intro k hk
    rw [h.support p hu ha (addOrderOf_eq_zero_iff.mpr hn) (n := k)
      (by simpa only [Nat.cast_zero,zero_dvd_iff] using hk) i x hi,zero_mul]
  have e := (h.series p i x hi w hw).unique (hasSum_single 0 v)
  rwa [zpow_zero,mul_one,hc i x hi] at e

theorem Section.terms_constant (h : Section B a A s) (p : Radial A) (hu : iSup U = ⊤)
    (ha : Closed a) (hm : addOrderOf (classOf hu a ha) = m) (q : Normalized a m) (n : ℤ) :
    ∃ c, ∀ i x, x ∈ U i → terms A s n i x = c := by
  by_cases hn : (m:ℤ) ∣ n
  · refine scalar_constant hu (h.terms_hol p n) ?_
    intro i j x hi hj
    rw [h.transition_law p n i j x hi hj,q.power hn i j x hi hj,one_mul]
  exact ⟨0,h.support p hu ha hm hn⟩

theorem Section.fixed_fiber (h : Section B a A s) (p : Radial A) (hu : iSup U = ⊤)
    (ha : Closed a) (hm : addOrderOf (classOf hu a ha) = m) (q : Normalized a m)
    (i j : I) (x y : X) (hi : x ∈ U i) (hj : y ∈ U j) :
    EqOn (s i x) (s j y) (A : Set ℂ) := by
  apply p.ext ((h.hol i).fiber hi) ((h.hol j).fiber hj)
  funext n
  obtain ⟨_,k⟩ := h.terms_constant p hu ha hm q n
  exact (k i x hi).trans (k j y hj).symm

end ANNS.ChapterIII.FiberExpansion

