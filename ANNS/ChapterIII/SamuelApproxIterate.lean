module

public import ANNS.ChapterIII.SamuelApproxClosure

/-! # ANNS III.2.71–72. Eliminating the error in the generating coefficients by finite iteration -/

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

theorem succ_approx (e : M ≤ N ⊔ J • M) (d : ℕ) :
    M ≤ N ⊔ J^d • M := by
  induction d with
  | zero =>
    rw [pow_zero,Submodule.one_smul]
    exact le_sup_right
  | succ d ih =>
    have a := Submodule.smul_mono (le_refl J) ih
    rw [Submodule.smul_sup,← Submodule.mul_smul,← pow_succ'] at a
    apply e.trans
    exact sup_le le_sup_left (a.trans (sup_le_sup Submodule.smul_le_right le_rfl))

theorem all_approx (e : ∀ d, M ≤ N ⊔ J • M ⊔ errorSpace J d) : M ≤ approx J N := by
  apply le_iInf
  intro d
  have t : M ≤ N ⊔ errorSpace J d ⊔ J • M := by
    rw [sup_right_comm]
    exact e d
  exact (succ_approx t d).trans (sup_le le_rfl ((pow_error J d M).trans le_sup_right))

theorem smul_approx (D : Ideal B) (h : g ∈ approx J M) (e : b ∈ D) :
    b • g ∈ approx J (D • M) := by
  apply approx_iff.mpr
  intro k
  obtain ⟨y,a,z,c,rfl⟩ := Submodule.mem_sup.mp (approx_iff.mp h k)
  rw [smul_add]
  exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem_smul e a,_,(errorSpace J k).smul_mem b c,rfl⟩

theorem approx_lift (p : M ≤ approx J N) : approx J M ≤ approx J N :=
  (approx_mono J p).trans (approx_closed _ _).le

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
