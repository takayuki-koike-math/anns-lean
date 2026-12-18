module

public import Oka.SharpKrull
public import Oka.NullIndex
public import Oka.Polarization

/-! One germ attains the nilpotence index. An entire finite-jet neighbourhood detects the lower bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable (f : J → Coeff S ⊤)

include b
omit [Fintype J] in
theorem test_power (p : Y) (n : ℕ) :
    index D b f p ≤ n ↔ ∀ x ∈ radicalAt D f p, x ^ n ∈ idealAt f p := by
  let _ := StalkRing.ring D p
  rw [index_le]
  apply Oka.Polarization.power_iff
  rw [StalkRing.unit_iff D b,map_natCast]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'

omit [Fintype J] in
theorem lower (p : Y) {r : ℕ} (h : r < index D b f p) :
    ∃ x ∈ radicalAt D f p, ∃ k : ℕ, ∀ z : stalk S p,
      z - x ∈ maximal D p ^ k → z ^ r ∉ idealAt f p := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  have := StalkRing.noetherian D b p
  have e := mt (test_power D b f p r).mpr h.not_ge
  push Not at e
  obtain ⟨x,hx,h⟩ := e
  exact ⟨x,hx,detect _ (StalkModule.maximal_ne_top p D b) _ h⟩

omit [Fintype J] in
theorem witness (p : Y) :
    ∃ x ∈ radicalAt D f p, ∃ k : ℕ, ∀ z ∈ radicalAt D f p, z - x ∈ maximal D p ^ k →
      ∀ n : ℕ, z ^ n ∈ idealAt f p ↔ index D b f p ≤ n := by
  let _ := StalkRing.ring D p
  by_cases e : index D b f p = 0
  · refine ⟨0,Ideal.zero_mem _,0,fun z hz _ n => ⟨fun _ => by omega,
      fun hn => (test_power D b f p n).mp hn z hz⟩⟩
  obtain ⟨x,hx,k,hk⟩ := lower D b f p (r := index D b f p - 1) (by omega)
  refine ⟨x,hx,k,fun z hz h n => ⟨fun hn => ?_,
    fun hn => (test_power D b f p n).mp hn z hz⟩⟩
  by_contra! lt
  apply hk z h
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (show n ≤ index D b f p - 1 from by omega)
  rw [eq,pow_add]
  exact Ideal.mul_mem_right _ _ hn
end Oka.Grauert.Nullstellensatz
