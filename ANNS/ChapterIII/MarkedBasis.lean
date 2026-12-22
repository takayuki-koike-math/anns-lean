module

public import ANNS.ChapterIII.MarkedChain

/-! # ANNS III.2.71–72. A finite basis of derivations from a system of parameters -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable [Fintype ι]

def combine (d : ι → FieldDer α) (v : ι → A) : FieldDer α where
  op := {
    toFun := fun x => ∑ i, v i * d i x
    map_zero' := by simp [FieldDer.zero]
    map_add' := by
      intro x y
      simp only [FieldDer.add,mul_add,Finset.sum_add_distrib] }
  leibniz := by
    intro x y
    change (∑ i, v i * d i (x*y)) = x * (∑ i, v i * d i y) + y * (∑ i, v i * d i x)
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [FieldDer.mul]
    ring
  constant := by
    intro c
    change (∑ i, v i * d i (α c)) = 0
    simp [FieldDer.constant]

theorem combine_apply (d : ι → FieldDer α) (v : ι → A) (x : A) :
    combine d v x = ∑ i, v i * d i x := rfl

theorem Frame.combine_coord (w : Frame α P ι) (v : ι → A) (i : ι) :
    combine w.dir v (w.coord i) = v i := by
  simp [combine_apply,w.delta]

variable [IsLocalRing A] [IsNoetherianRing A]
variable (w : Frame α (maximalIdeal A) ι)
include w

theorem Frame.expansion (hc : Coeff α) (d : FieldDer α) (x : A) :
    d x = ∑ i, d (w.coord i) * w.dir i x := by
  let v i := d (w.coord i)
  have h := AlongMap.post (RingHom.id A) d
  have g := AlongMap.post (RingHom.id A) (combine w.dir v)
  exact congrFun (maps_unique h g hc w.gen (fun i => w.inside i)
    (fun i => (w.combine_coord v i).symm)) x

theorem Frame.jacobian (hc : Coeff α) (x : A) :
    jac α x = Ideal.span {x} ⊔ Ideal.span (range (fun i => w.dir i x)) := by
  refine le_antisymm (jac_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) ?_)
    (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (equation α x)) (Ideal.span_le.mpr ?_))
  · intro d
    rw [w.expansion hc d x]
    apply Ideal.mem_sup_right
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (mem_range_self i))
  rintro _ ⟨i,rfl⟩
  exact differential _ _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
