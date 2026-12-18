module

public import Oka.ClosedQuotientMembership
public import Oka.IdealSteinRadical

/-! An upper semicontinuous exponent for local systems of ideals, including nonreduced ambient spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable {G : ∀ y : Y, Ideal (stalk S y)}

variable (b : Atlas B)

theorem near_power (g : Local G) (h : Local F) (n : ℕ)
    (k : power D G n y ≤ F y) : ∀ᶠ z in 𝓝 y, power D G n z ≤ F z :=
  nearby_le F (g.pow D n) (membership F h) k

include b in
theorem exponent_exists (k : G y ≤ radical D F y) : ∃ n : ℕ, power D G n y ≤ F y := by
  let _ := StalkRing.ring D y
  have := StalkRing.noetherian D b y
  exact Ideal.exists_pow_le_of_le_radical_of_fg (show G y ≤ (F y).radical from k)
    (IsNoetherian.noetherian _)

include b in
theorem exponent_near (g : Local G) (h : Local F) (k : G y ≤ radical D F y) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 y, power D G n z ≤ F z := by
  obtain ⟨n,t⟩ := exponent_exists D F b k
  exact ⟨n,near_power D F g h n t⟩

def exponent (y : Y) : ℕ :=
  Nat.find (exponent_exists D F b (G := radical D F) (y := y) le_rfl)

theorem exponent_le (y : Y) (n : ℕ) :
    exponent D F b y ≤ n ↔ power D (radical D F) n y ≤ F y := by
  let _ := StalkRing.ring D y
  refine ⟨fun h => ?_,Nat.find_min' (exponent_exists D F b (G := radical D F) le_rfl)⟩
  have k : power D (radical D F) (exponent D F b y) y ≤ F y :=
    Nat.find_spec (exponent_exists D F b (G := radical D F) le_rfl)
  exact (Ideal.pow_le_pow_right h).trans k

theorem exponent_upper (h : Local F) (y : Y) :
    ∀ᶠ z in 𝓝 y, exponent D F b z ≤ exponent D F b y := by
  have k := (exponent_le D F b y _).mp le_rfl
  exact (near_power D F (h.radical_local D b) h _ k).mono fun z hz =>
    (exponent_le D F b z _).mpr hz

theorem exponent_zero (y : Y) : exponent D F b y = 0 ↔ y ∉ zeros F := by
  let _ := StalkRing.ring D y
  rw [← Nat.le_zero,exponent_le]
  change (radical D F y) ^ 0 ≤ F y ↔ ¬ (F y ≠ ⊤)
  rw [pow_zero,Ideal.one_eq_top,top_le_iff,not_not]

theorem vanishing_power (h : Local F) (y : Y) :
    ∀ᶠ z in 𝓝 y, power D (Components.along D (zeros F)) (exponent D F b y) z ≤ F z := by
  rw [← h.radical_eq D b]
  exact (exponent_upper D F b h y).mono fun z hz => (exponent_le D F b z _).mp hz
end Oka.Grauert.ClosedQuotient
