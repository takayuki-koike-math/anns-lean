module

public import Oka.ClosedQuotientExponent

/-! A single power of the vanishing ideal suffices on a neighbourhood of any compact set. -/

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
variable (b : Atlas B) (h : IdealFamily.Local F)

include h
theorem compact_exponent (k : IsCompact E) :
    ∃ n : ℕ, ∀ y ∈ E, exponent D F b y ≤ n := by
  apply k.induction_on (p := fun L => ∃ n : ℕ, ∀ y ∈ L, exponent D F b y ≤ n)
  · exact ⟨0,by simp⟩
  · rintro L T i ⟨n,e⟩
    exact ⟨n,fun _ t => e _ (i t)⟩
  · rintro L T ⟨n,e⟩ ⟨m,t⟩
    refine ⟨max n m,?_⟩
    rintro y (hy|hy)
    · exact (e y hy).trans (le_max_left _ _)
    · exact (t y hy).trans (le_max_right _ _)
  · intro y _
    exact ⟨_,mem_nhdsWithin_of_mem_nhds (exponent_upper D F b h y),exponent D F b y,fun _ t => t⟩

include b
theorem compact_power (k : IsCompact E) :
    ∃ (U : Opens Y) (n : ℕ), E ⊆ U ∧
      ∀ y ∈ U, power D (Components.along D (zeros F)) n y ≤ F y := by
  obtain ⟨n,en⟩ := compact_exponent D F b h k
  rw [← h.radical_eq D b]
  let G := power D (radical D F) n
  have op := open_le F ((h.radical_local D b).pow D n) (membership F h)
  exact ⟨⟨{y | G y ≤ F y},op⟩,n,fun y hy => (exponent_le D F b y n).mp (en y hy),
    fun _ hy => hy⟩

theorem compact_support (k : IsCompact (zeros F)) :
    ∃ n : ℕ, power D (Components.along D (zeros F)) n ≤ F := by
  obtain ⟨n,en⟩ := compact_exponent D F b h k
  rw [← h.radical_eq D b]
  refine ⟨n,fun y => (exponent_le D F b y n).mp ?_⟩
  by_cases hy : y ∈ zeros F
  · exact en y hy
  rw [(exponent_zero D F b y).mpr hy]
  exact Nat.zero_le _
end Oka.Grauert.ClosedQuotient
