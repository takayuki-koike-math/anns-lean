module

public import Oka.HyperAdditiveInvariant

/-! Cancellation of image contributions on a finite support of an arbitrary complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
namespace AdditiveInvariant
variable {ι : Type} {c : ComplexShape ι} {K : HomologicalComplex D c} {F : Finset ι}
variable (u : AdditiveInvariant P w)
include u

theorem zero_image {g : A ⟶ B} (e : g = 0) : w (Abelian.image g) = 0 := by
  apply u.vanishes
  rw [IsZero.iff_id_eq_zero,← cancel_epi (Abelian.factorThruImage g),
    ← cancel_mono (Abelian.image.ι g),comp_id,Abelian.image.fac,comp_zero,zero_comp,e]

variable (z : ∀ i ∉ F, IsZero (K.X i))
include z

theorem in_sum (s : ι → ℤ) (j : ι) :
    ∑ i ∈ F, s j * w (Abelian.image (K.d i j)) =
      s j * w (Abelian.image (K.d (c.prev j) j)) := by
  refine Finset.sum_eq_single _ ?_ ?_
  · intro i _ h
    rw [u.zero_image (K.shape i j (fun e => h (c.prev_eq' e).symm)),mul_zero]
  · intro h
    rw [u.zero_image ((z _ h).eq_of_src (K.d _ j) _),mul_zero]

theorem out_sum (s : ι → ℤ) (i : ι) :
    ∑ j ∈ F, s i * w (Abelian.image (K.d i j)) =
      s i * w (Abelian.image (K.d i (c.next i))) := by
  refine Finset.sum_eq_single _ ?_ ?_
  · intro j _ h
    rw [u.zero_image (K.shape i j (fun e => h (c.next_eq' e).symm)),mul_zero]
  · intro h
    rw [u.zero_image ((z _ h).eq_of_tgt (K.d i _) _),mul_zero]

theorem cancel {s : ι → ℤ} (e : Alternates c s) :
    (∑ j ∈ F, s j * w (Abelian.image (K.d (c.prev j) j))) +
      (∑ i ∈ F, s i * w (Abelian.image (K.d i (c.next i)))) = 0 := by
  simp_rw [← u.in_sum z,← u.out_sum z]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← add_mul]
  by_cases a : c.Rel i j
  · rw [add_comm,e _ _ a,zero_mul]
  · rw [u.zero_image (K.shape i j a),mul_zero]
end AdditiveInvariant
end Oka.Grauert.Hyper.Numeric
