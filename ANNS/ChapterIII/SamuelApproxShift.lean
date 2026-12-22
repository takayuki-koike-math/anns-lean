module

public import ANNS.ChapterIII.SamuelApproxIterate

/-! # ANNS III.2.71–72. Shifts, coefficient ideals and passage to a single row -/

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

theorem push_approx (h : g ∈ approx J M) (t : Multiset ι)
    (p : ∀ y ∈ M, push t y ∈ N) : push t g ∈ approx J N := by
  apply approx_iff.mpr
  intro k
  obtain ⟨y,a,z,c,rfl⟩ := Submodule.mem_sup.mp (approx_iff.mp h k)
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,p _ a,_,push_error c t,rfl⟩

theorem push_scale (h : g ∈ J • M) (t : Multiset ι)
    (p : ∀ y ∈ M, push t y ∈ N) : push t g ∈ J • N := by
  refine Submodule.smul_induction_on (p := fun y => push t y ∈ J • N) h ?_ ?_
  · intro c hc y hy
    rw [map_smul]
    exact Submodule.smul_mem_smul hc (p _ hy)
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem single_approx (h : g ∈ approx J M)
    (q : ∀ y ∈ M, y s ∈ J ^ n) : g s ∈ J ^ n := by
  obtain ⟨y,a,b⟩ := approx_get h (n + s.card)
  have t : g s - y s ∈ J ^ n := by
    simpa only [Pi.sub_apply,Nat.add_sub_cancel] using b s
  exact (Submodule.sub_mem_iff_left _ (q y a)).mp t

theorem approx_eq (J : Ideal B) (M : Submodule B (Multiset ι → B)) (k : ℕ) :
    approx J M ⊔ errorSpace J k = M ⊔ errorSpace J k :=
  le_antisymm (sup_le (approx_le _ _ k) le_sup_right) (sup_le_sup (le_approx _ _) le_rfl)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
