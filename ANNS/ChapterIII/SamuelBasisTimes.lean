module

public import ANNS.ChapterIII.SamuelBasisSource

/-! # ANNS III.2.71–72. Comparison with multiplication by a coordinate monomial modulo the coefficient ideal -/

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

theorem leading_times (e : w.Leading o s a) (t : Multiset ι) :
    w.Leading o (s+t) (w.monomial t*a) := by
  induction t using Multiset.induction_on with
  | empty => simpa [monomial] using e
  | cons i t ih =>
    have l : w.monomial (i ::ₘ t) = w.coord i * w.monomial t := by simp [monomial]
    rw [Multiset.add_cons,l,mul_assoc]
    exact w.leading_shift o ih i

theorem series_times (h : a ∈ I) (t : Multiset ι) :
    w.series (w.monomial t*a) - push t (w.series a) ∈ maximalIdeal A • w.source I := by
  induction t using Multiset.induction_on with
  | empty => simp [monomial]
  | cons i t ih =>
    have l : w.monomial (i ::ₘ t) = w.coord i * w.monomial t := by simp [monomial]
    rw [l,mul_assoc,w.series_coord,push_step,add_sub_assoc,← map_sub]
    refine Submodule.add_mem _ (Submodule.smul_mem_smul (w.toFrame.inside i)
      (w.series_mem (Ideal.mul_mem_left _ _ h))) ?_
    have q := push_scale ih ({i} : Multiset ι) (N := w.source I)
      (fun _ b => w.push_mem b _)
    rwa [show ({i} : Multiset ι) = i ::ₘ 0 from rfl,push_step,push_zero] at q

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
