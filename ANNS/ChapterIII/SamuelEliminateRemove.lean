module

public import ANNS.ChapterIII.SamuelEliminateSplit

/-! # ANNS III.2.71–72. An extra coefficient power eliminates the current position -/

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
variable [IsLocalRing B] {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}
variable [Fintype σ]
namespace Prepared

variable (a₀ : Prepared o p G k)
include a₀

theorem remove_column (e : p l + t = s) (h : g ∈ maximalIdeal B^n • fromRow o p G s)
    (u : g s ∈ maximalIdeal B ^ (n+1)) : g ∈ level G n (later o p G s) := by
  obtain ⟨b,v⟩ := a₀.split e h
  have q := a₀.level_row v
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Submodule.sub_mem_iff_right _ u] at q
  have d := a₀.head l t
  rw [e] at d
  have a := SurfaceDescent.cancel_unit d.unit q
  exact (Submodule.sub_mem_iff_left _ (level_right
    (Submodule.smul_mem_smul a (pool_mem G l t)))).mp v

theorem remove (h : g ∈ maximalIdeal B^n • fromRow o p G s)
    (u : g s ∈ maximalIdeal B ^ (n+1)) : g ∈ level G n (later o p G s) := by
  by_cases e : ∃ l t, p l + t = s
  · obtain ⟨l,t,a⟩ := e
    exact a₀.remove_column a h u
  have r : fromRow o p G s ≤ later o p G s :=
    shift_mono G fun i v b => lt_of_le_of_ne b (fun t => e ⟨i,v,key_inj o t.symm⟩)
  exact level_left ((Submodule.smul_mono le_rfl r) h)

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
