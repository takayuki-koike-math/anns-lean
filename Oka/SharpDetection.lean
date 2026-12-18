module

public import Oka.SharpKrull

/-! The first power lying in an ideal can only decrease under sufficiently accurate approximation, including the case of infinite order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (m : Ideal R)

theorem detect_powers (h : m ≠ ⊤) (I : Ideal R) (x : R) :
    ∃ k : ℕ, ∀ z : R, z - x ∈ m ^ k → ∀ n : ℕ, z ^ n ∈ I → x ^ n ∈ I := by
  by_cases e : ∃ n : ℕ, x ^ n ∈ I
  · let r := Nat.find e
    have good (n : ℕ) (hn : r ≤ n) : x ^ n ∈ I := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add]
      exact Ideal.mul_mem_right _ _ (Nat.find_spec e)
    by_cases hr : r = 0
    · exact ⟨0,fun _ _ n _ => good n (by omega)⟩
    have hx : x ^ (r-1) ∉ I := Nat.find_min e (show r - 1 < r from by omega)
    obtain ⟨k,hk⟩ := detect m h I hx
    refine ⟨k,fun z hz n hn => good n ?_⟩
    by_contra! lt
    apply hk z hz
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show n ≤ r - 1 from by omega)
    rw [ht,pow_add]
    exact Ideal.mul_mem_right _ _ hn
  have hx : x ^ 1 ∉ I.radical := by
    rw [pow_one,Ideal.mem_radical_iff]
    exact e
  obtain ⟨k,hk⟩ := detect m h I.radical hx
  refine ⟨k,fun z hz n hn => False.elim (hk z hz ?_)⟩
  rw [pow_one,Ideal.mem_radical_iff]
  exact ⟨n,hn⟩

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (b : Atlas B)
include b

theorem detect_local (p : Y) (I : Ideal (stalk S p)) (x : stalk S p) :
    ∃ k : ℕ, ∀ z : stalk S p, z - x ∈ maximal D p ^ k → ∀ n : ℕ, z ^ n ∈ I → x ^ n ∈ I := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.isLocal D b p
  have := StalkRing.noetherian D b p
  exact detect_powers _ (StalkModule.maximal_ne_top p D b) I x
end Oka.Grauert.Nullstellensatz
