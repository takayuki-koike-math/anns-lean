module

public import ANNS.ChapterIII.SamuelEliminateLevel

/-! # ANNS III.2.71–72. Isolating a single representative of the current leading index -/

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

theorem later_row (e : g ∈ later o p G s) : g s ∈ maximalIdeal B :=
  eval_span (C := fun i t => key o s < key o (p i+t))
    (fun i t h => (a₀.head i t).earlier _ h) e

theorem level_row (e : g ∈ level G n (later o p G s)) :
    g s ∈ maximalIdeal B ^ (n+1) := by
  apply single_approx e
  intro y h
  obtain ⟨v,l,z,u,rfl⟩ := Submodule.mem_sup.mp h
  exact Ideal.add_mem _ (eval_power (fun _ a => by rw [pow_one]; exact a₀.later_row a) l)
    (eval_smul u s)

theorem from_column (e : p l + t = s) :
    fromRow o p G s ≤ Submodule.span B {push t (G l)} ⊔ reductions o p G s := by
  apply shift_le
  intro i u a
  rcases le_or_gt (key o (p i + u)) (key o s) with b|b
  · have q : p i + u = s := key_inj o (le_antisymm b a)
    obtain ⟨c,v⟩ := a₀.pair q e
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ c (Submodule.subset_span rfl),
      _,v,add_sub_cancel _ _⟩
  exact Submodule.mem_sup_right (le_approx _ _ (Submodule.mem_sup_left (later_mem G b)))

theorem split (e : p l + t = s) (h : g ∈ maximalIdeal B^n • fromRow o p G s) :
    ∃ b : B, g - b • push t (G l) ∈ level G n (later o p G s) := by
  have a := Submodule.smul_mono (le_refl (maximalIdeal B ^ n)) (a₀.from_column e) h
  rw [Submodule.smul_sup] at a
  obtain ⟨y,v,z,q,rfl⟩ := Submodule.mem_sup.mp a
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp (Submodule.smul_le_right v)
  refine ⟨b,?_⟩
  rw [add_sub_cancel_left]
  exact (Submodule.smul_le.mpr (fun _ l _ b => reduction_level b l)) q

end Prepared

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
