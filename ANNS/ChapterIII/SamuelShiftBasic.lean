module

public import ANNS.ChapterIII.SamuelPersistInduction

/-! # ANNS III.2.71–72. Linear operators for multiplication by a variable on derivative arrays -/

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

/-- Multiplication by one variable in arrays of derivatives at zero. -/
def pushVar (i : ι) : (Multiset ι → B) →ₗ[B] (Multiset ι → B) where
  toFun g s := s.count i • g (s.erase i)
  map_add' g h := by
    funext s
    exact smul_add _ _ _
  map_smul' b g := by
    funext s
    exact smul_comm _ b _

theorem push_cons (i : ι) (g : Multiset ι → B) (s : Multiset ι) :
    pushVar i g (i ::ₘ s) = (s.count i + 1) • g s := by
  change Multiset.count i (i ::ₘ s) • g ((i ::ₘ s).erase i) = _
  rw [Multiset.erase_cons_head,Multiset.count_cons_self]

theorem push_miss (h : i ∉ s) (g : Multiset ι → B) : pushVar i g s = 0 := by
  change s.count i • g (s.erase i) = 0
  rw [Multiset.count_eq_zero_of_notMem h,zero_smul]

theorem push_other (h : i ≠ j) (g : Multiset ι → B) (s : Multiset ι) :
    pushVar i g (j ::ₘ s) = s.count i • g (j ::ₘ s.erase i) := by
  change Multiset.count i (j ::ₘ s) • g ((j ::ₘ s).erase i) = _
  rw [Multiset.count_cons_of_ne h,Multiset.erase_cons_tail s (Ne.symm h)]

theorem push_comm (i j : ι) (g : Multiset ι → B) :
    pushVar i (pushVar j g) = pushVar j (pushVar i g) := by
  by_cases h : i = j
  · rw [h]
  funext s
  by_cases e : i ∈ s
  · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem e
    rw [push_cons,push_other (Ne.symm h),push_cons,Multiset.count_erase_of_ne h]
    exact smul_comm _ _ _
  rw [push_miss e]
  by_cases f : j ∈ s
  · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem f
    rw [push_cons,push_miss (fun a => e (Multiset.mem_cons_of_mem a)),smul_zero]
  rw [push_miss f]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
