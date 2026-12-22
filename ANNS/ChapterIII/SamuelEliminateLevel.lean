module

public import ANNS.ChapterIII.SamuelEliminateValue

/-! # ANNS III.2.71–72. The two consecutive coefficient powers in an elimination step -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}

/-- Include columns whose first index is at or after the specified position. -/
def fromRow (o : MonomialOrder ι) (p : σ → Multiset ι) (G : σ → Multiset ι → B)
    (s : Multiset ι) := shiftSpan G (fun i t => key o s ≤ key o (p i+t))

variable [IsLocalRing B]

/-- At this stage the indicated submodule has coefficients in the
given power. All other columns are allowed with one higher power. -/
def level (G : σ → Multiset ι → B) (n : ℕ) (M : Submodule B (Multiset ι → B)) :=
  approx (maximalIdeal B) (maximalIdeal B ^ n • M ⊔ maximalIdeal B ^ (n+1) • pool G)

theorem level_mono (G : σ → Multiset ι → B) (n : ℕ) (e : L ≤ M) :
    level G n L ≤ level G n M :=
  approx_mono _ (sup_le_sup (Submodule.smul_mono le_rfl e) le_rfl)

theorem level_left (e : g ∈ maximalIdeal B ^ n • M) : g ∈ level G n M :=
  le_approx _ _ (Submodule.mem_sup_left e)

theorem level_right (e : g ∈ maximalIdeal B ^ (n+1) • pool G) : g ∈ level G n M :=
  le_approx _ _ (Submodule.mem_sup_right e)

theorem reduction_level (e : g ∈ reductions o p G s) (h : b ∈ maximalIdeal B ^ n) :
    b • g ∈ level G n (later o p G s) := by
  have t := smul_approx _ e h
  rwa [Submodule.smul_sup,← Submodule.mul_smul,← pow_succ] at t

theorem level_closed (G : σ → Multiset ι → B) (n : ℕ) (M : Submodule B (Multiset ι → B)) :
    approx (maximalIdeal B) (level G n M) = level G n M := approx_closed _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
