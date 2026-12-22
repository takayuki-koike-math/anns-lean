module

public import ANNS.ChapterIII.MarkedArithmetic
public import ANNS.ChapterIII.SurfaceFrameTransfer

/-! # ANNS III.2.71–72. Intrinsic ideals of derivatives and their order filtration -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

def diff (α : ℂ →+* A) (D : Ideal A) : Ideal A := ⨆ x ∈ D, jac α x

theorem diff_le {J : Ideal A} (h : D ≤ J)
    (g : ∀ x ∈ D, ∀ d : FieldDer α, d x ∈ J) : diff α D ≤ J :=
  iSup₂_le fun _ hx => jac_le (h hx) (g _ hx)

theorem jac_sub (α : ℂ →+* A) (h : x ∈ D) : jac α x ≤ diff α D :=
  le_iSup₂_of_le x h le_rfl

theorem sub_diff (α : ℂ →+* A) (D : Ideal A) : D ≤ diff α D :=
  fun x hx => jac_sub α hx (equation α x)

theorem deriv_mem (h : x ∈ D) (d : FieldDer α) : d x ∈ diff α D :=
  jac_sub α h (differential d x)

theorem diff_mono (α : ℂ →+* A) (h : D ≤ P) : diff α D ≤ diff α P :=
  iSup₂_le fun _ hx => jac_sub α (h hx)

theorem diff_estimate (α : ℂ →+* A) (h : D ≤ P ^ (n+1)) : diff α D ≤ P ^ n :=
  iSup₂_le fun _ hx => jac_estimate α (h hx)

def jet (α : ℂ →+* A) (D : Ideal A) : ℕ → Ideal A
  | 0 => D
  | n+1 => diff α (jet α D n)

theorem jet_add (α : ℂ →+* A) (D : Ideal A) (i j : ℕ) :
    jet α D (i+j) = jet α (jet α D i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,jet,ih]; rfl

theorem jet_mono (α : ℂ →+* A) (D : Ideal A) : Monotone (jet α D) :=
  monotone_nat_of_le_succ fun n => sub_diff α (jet α D n)

theorem jet_estimate (α : ℂ →+* A) (h : D ≤ P ^ (n+k)) : jet α D k ≤ P ^ n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    rw [jet]
    exact diff_estimate α (ih (n := n+1) (by rw [show n+1+k = n+(k+1) by omega]; exact h))

theorem diff_map_le (e : A ≃+* B) (h : ∀ c, e (α c) = β c) (D : Ideal A) :
    diff β (Ideal.map e.toRingHom D) ≤ Ideal.map e.toRingHom (diff α D) := by
  apply diff_le (Ideal.map_mono (sub_diff α D))
  intro x hx d
  obtain ⟨y,hy,rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
  exact (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mpr
    ⟨_,deriv_mem hy (d.pull e h),d.pull_apply e h y⟩

theorem diff_map (e : A ≃+* B) (h : ∀ c, e (α c) = β c) (D : Ideal A) :
    diff β (Ideal.map e.toRingHom D) = Ideal.map e.toRingHom (diff α D) := by
  refine le_antisymm (diff_map_le e h D) ?_
  apply Ideal.map_le_iff_le_comap.mpr
  apply diff_le
  · intro z hz
    exact sub_diff β _ (Ideal.mem_map_of_mem e.toRingHom hz)
  intro z hz d
  have a := deriv_mem (Ideal.mem_map_of_mem e.toRingHom hz) (d.pull e.symm (inv_scalar e h))
  change e (d (e.symm (e z))) ∈ _ at a
  rwa [e.symm_apply_apply] at a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
