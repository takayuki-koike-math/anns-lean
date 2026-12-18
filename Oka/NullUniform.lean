module

public import Oka.NullGlobalIdeal
public import Oka.NullJump

/-! The exponent for the entire vanishing ideal is bounded on compact sets. Over a Stein space its global power is contained in the ideal exactly when the same exponent works in all stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤)

include b

theorem compact_index {K : Set Y} (h : IsCompact K) :
    ∃ n : ℕ, ∀ p ∈ K, index D b f p ≤ n := by
  apply h.induction_on (p := fun L => ∃ n : ℕ, ∀ p ∈ L, index D b f p ≤ n)
  · exact ⟨0,by simp⟩
  · rintro L T i ⟨n,e⟩
    exact ⟨n,fun _ h => e _ (i h)⟩
  · rintro L T ⟨n,e⟩ ⟨m,k⟩
    refine ⟨max n m,?_⟩
    rintro y (hy|hy)
    · exact (e y hy).trans (le_max_left _ _)
    · exact (k y hy).trans (le_max_right _ _)
  · intro p _
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (upper D b f p),index D b f p,fun _ h => h⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include H hs

theorem global_power (n : ℕ) :
    vanishingIdeal D f ^ n ≤ ideal f ↔ ∀ p, index D b f p ≤ n := by
  let _ := Adic.ring D
  have e (p : Y) : Ideal.map (global S p) (vanishingIdeal D f ^ n) = radicalAt D f p ^ n := by
    let _ := StalkRing.ring D p
    rw [Ideal.map_pow,stalk_radical D b f H hs]
  constructor
  · intro h p
    apply (index_le D b f p n).mpr
    exact (e p).ge.trans ((Ideal.map_mono h).trans (germ_ideal f p).le)
  intro h x hx
  apply (global_iff D f x H hs).mpr
  intro p
  exact (index_le D b f p n).mp (h p) ((e p).le (Ideal.mem_map_of_mem _ hx))

theorem compact_power (k : IsCompact (zeroSet D f)) :
    ∃ n : ℕ, 0 < n ∧ vanishingIdeal D f ^ n ≤ ideal f := by
  obtain ⟨n,hn⟩ := compact_index D b f k
  refine ⟨n+1,Nat.succ_pos _,(global_power D b f H hs _).mpr fun y => ?_⟩
  by_cases h : y ∈ zeroSet D f
  · exact (hn y h).trans (Nat.le_succ _)
  rw [(index_zero D b f _).mpr h]
  exact Nat.zero_le _

theorem compact_radical (k : IsCompact (zeroSet D f)) :
    let _ := Adic.ring D
    (ideal f).radical = vanishingIdeal D f := by
  let _ := Adic.ring D
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨n,h⟩ := Ideal.mem_radical_iff.mp hx
    exact (vanishes_iff D f x).mpr (vanish_of_power D f x h)
  obtain ⟨n,_,h⟩ := compact_power D b f H hs k
  intro g hg
  exact Ideal.mem_radical_iff.mpr ⟨n,h (Ideal.pow_mem_pow hg n)⟩
end Oka.Grauert.Nullstellensatz
