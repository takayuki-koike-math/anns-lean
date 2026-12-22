module

public import ANNS.ChapterIII.MarkedBasis

/-! # ANNS III.2.71–72. Generating the differential ideal and the Leibniz bound -/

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

theorem diff_span_le {s : ι → A} (e : D = Ideal.span (range s)) (g : ∀ i, jac α (s i) ≤ P) :
    diff α D ≤ P := by
  have h : D ≤ P := by
    rw [e]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact g i (equation α _)
  apply diff_le h
  intro z hz d
  rw [e] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact g i (differential d _)
  | zero => rw [d.zero]; exact P.zero_mem
  | add u v _ _ hu hv => rw [d.add]; exact P.add_mem hu hv
  | smul r v hv ih =>
    change d (r*v) ∈ P
    rw [d.mul]
    exact P.add_mem (P.mul_mem_left _ ih) (P.mul_mem_right _ (h (e.ge hv)))

theorem Frame.diff_generators [Fintype ι] [IsLocalRing A] [IsNoetherianRing A]
    (w : Frame α (maximalIdeal A) ι) (hc : Coeff α) {σ : Type} {s : σ → A}
    (e : D = Ideal.span (range s)) :
    diff α D = D ⊔ Ideal.span (range fun p : ι × σ => w.dir p.1 (s p.2)) := by
  refine le_antisymm (diff_span_le e ?_) (sup_le (sub_diff _ _) (Ideal.span_le.mpr ?_))
  · intro j
    rw [w.jacobian hc]
    apply sup_le_sup
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (e.ge (Ideal.subset_span (mem_range_self j)))
    apply Ideal.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨(i,j),rfl⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact deriv_mem (e.ge (Ideal.subset_span (mem_range_self j))) (w.dir i)

theorem diff_mul (α : ℂ →+* A) (D P : Ideal A) :
    diff α (D*P) ≤ D * diff α P ⊔ P * diff α D := by
  apply diff_le ((Ideal.mul_mono le_rfl (sub_diff α _)).trans le_sup_left)
  intro x hx d
  refine Submodule.smul_induction_on (I := D) (N := P)
    (p := fun z => d z ∈ D * diff α P ⊔ P * diff α D) hx ?_ ?_
  · intro u hu v hv
    change d (u*v) ∈ _
    rw [d.mul]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_mul hu (deriv_mem hv d)))
      (Ideal.mem_sup_right (Ideal.mul_mem_mul hv (deriv_mem hu d)))
  intro u v hu hv
  rw [d.add]
  exact Ideal.add_mem _ hu hv

theorem diff_pow (α : ℂ →+* A) (D : Ideal A) (n : ℕ) :
    diff α (D ^ (n+1)) ≤ D ^ n * diff α D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ D (n+1)]
    apply (diff_mul α _ _).trans
    refine sup_le le_rfl ?_
    rw [pow_succ',mul_assoc]
    rw [pow_succ'] at ih
    exact Ideal.mul_mono le_rfl ih

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
