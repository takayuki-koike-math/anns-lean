module

public import ANNS.ChapterIII.SamuelBasisTimes

/-! # ANNS III.2.71–72. Cancelling a leading coefficient using the coefficient field -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)

variable {M : Submodule A (Multiset ι → A)} {o : MonomialOrder ι} {t₀ : Multiset ι → A}

namespace Axes

theorem has_leader (o : MonomialOrder ι) (e : a ∉ maximalIdeal A ^ (k+1)) :
    ∃ s : Cut ι k, w.Leading o s.val a := by
  let T := {t : Cut ι k | w.entry t.val a ≠ 0}
  have ne : T.Nonempty := by
    obtain ⟨s,u⟩ := Function.ne_iff.mp (mt (w.row_zero a).mp e)
    exact ⟨s,u⟩
  obtain ⟨s,hs,r⟩ := exists_min_image T (fun u => key o u.val) (toFinite _) ne
  refine ⟨s,fun t => hs ((w.entry_zero _ _).mpr t),?_⟩
  intro t ht
  apply (w.entry_zero _ _).mp
  by_contra g
  exact ht.not_ge (r ⟨t,(key_degree o ht).trans s.property⟩ g)

theorem cancel_leader (p : w.Leading o s x) (q : w.Leading o s y) :
    ∃ c : ℂ, ∀ t, key o t ≤ key o s → w.op t (x - α c*y) ∈ maximalIdeal A := by
  have e : w.entry s y ≠ 0 := mt (w.entry_zero s y).mp q.1
  refine ⟨w.entry s x / w.entry s y,fun t l => ?_⟩
  rw [← series_value,map_sub,series_scale,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    series_value,series_value]
  rcases lt_or_eq_of_le l with a|a
  · exact Ideal.sub_mem _ (p.2 _ a) (Ideal.mul_mem_left _ _ (q.2 _ a))
  have j := key_inj o a
  subst t
  rw [← value_zero w.coeff,map_sub,map_mul,value_const]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ e).symm

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
