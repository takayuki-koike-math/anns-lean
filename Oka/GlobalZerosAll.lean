module

public import Oka.GlobalZerosCompact

/-! On a holomorphically convex reduced space the unrestricted Nullstellensatz, the weak Nullstellensatz for all ideals, and Noetherianity are equivalent to compactness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (H : Convexity.Convex A) (a : Atlas A)

def Weak (A : Functions X) : Prop := ∀ I : Ideal A.Global, I ≠ ⊤ → (locus I).Nonempty

def Strong (A : Functions X) : Prop :=
  let _ := Adic.ring (unthick A)
  ∀ I : Ideal A.Global, I.radical = zeroIdeal (unthick A) (locus I)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem strong_weak (h : Strong A) : Weak A := by
  let _ := Adic.ring (unthick A)
  intro I hi
  by_contra e
  apply hi
  apply Ideal.radical_eq_top.mp
  rw [h I]
  exact (Ideal.eq_top_iff_one _).mpr fun p hp => False.elim (e ⟨p,hp⟩)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem radical_zero (I : Ideal A.Global) :
    let _ := Adic.ring (unthick A)
    I.radical ≤ zeroIdeal (unthick A) (locus I) := by
  let _ := Adic.ring (unthick A)
  dsimp only
  intro s hs p hp
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hs
  change A.ev (⟨p,trivial⟩ : (⊤ : Opens X)) s = 0
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow]
  exact hp _ hn

include H a

theorem noetherian_iff : IsNoetherianRing A.Global ↔ CompactSpace X := by
  constructor
  · intro h
    by_contra k
    obtain ⟨I,_,n,_⟩ := free_ideal H a k
    exact n ((isNoetherianRing_iff_ideal_fg _).mp h I)
  intro k
  exact (isNoetherianRing_iff_ideal_fg _).mpr fun I => (compact_ideal H a I).1

theorem weak_iff : Weak A ↔ CompactSpace X := by
  constructor
  · intro h
    by_contra k
    obtain ⟨I,l,_,e⟩ := free_ideal H a k
    obtain ⟨x,hx⟩ := h I l
    rw [e] at hx
    exact hx
  intro k I h
  by_contra e
  apply h
  rw [(compact_ideal H a I).2]
  exact (Ideal.eq_top_iff_one _).mpr fun p hp => False.elim (e ⟨p,hp⟩)

theorem strong_iff : Strong A ↔ CompactSpace X := by
  refine ⟨fun h => (weak_iff H a).mp (strong_weak h),?_⟩
  let _ := Adic.ring (unthick A)
  intro h
  unfold Strong
  dsimp only
  intro I
  exact le_antisymm (radical_zero I) ((compact_ideal H a I).2.ge.trans Ideal.le_radical)
end Oka.Grauert.GlobalZeros
