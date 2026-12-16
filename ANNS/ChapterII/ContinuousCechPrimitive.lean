module

public import ANNS.ChapterII.ContinuousCechValues

/-! # ANNS II.3.86. A continuous primitive obtained by a locally finite partition of unity -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace ExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} {n : ℕ}

variable (ρ : PartitionOfUnity ι X Set.univ)
variable (hρ : ρ.IsSubordinate fun j ↦ (U j : Set X))

def average (c : A (scalars X) U (n+1)) (t : Fin (n+1) → ι) (x : X) : ℂ :=
  ∑ j ∈ ρ.finsupport x, ρ j x • ev c (Fin.cons j t) x

include hρ in
theorem continuous_average (c : A (scalars X) U (n+1)) (t : Fin (n+1) → ι)
    (x : X) (hx : x ∈ meet U t) : ContinuousAt (average ρ c t) x := by
  let g (j : ι) (y : X) := ρ j y • ev c (Fin.cons j t) y
  have hg (j : ι) (hj : j ∈ ρ.fintsupport x) : ContinuousAt (g j) x :=
    (ρ j).continuous.continuousAt.smul
      (ev_continuous _ _ (cons_mem t hx (hρ j ((ρ.mem_fintsupport_iff x j).mp hj))))
  have h : ContinuousAt (fun y ↦ ∑ j ∈ ρ.fintsupport x, g j y) x :=
    tendsto_finsetSum _ hg
  apply h.congr
  filter_upwards [ρ.eventually_finsupport_subset x] with y hy
  apply Eq.symm
  apply Finset.sum_subset hy
  intro j _ hj
  have e : ρ j y = 0 := by simpa only [ρ.mem_finsupport, Function.mem_support, not_not] using hj
  simp [e]

include hρ in
def primitive (c : A (scalars X) U (n+1)) : A (scalars X) U n :=
  fun t ↦ ⟨fun x ↦ average ρ c t x.val,
    continuousOn_iff_continuous_domRestrict.mp (fun _ hx ↦
      (continuous_average ρ hρ c t _ hx).continuousWithinAt)⟩

theorem inserted_eq (c : A (scalars X) U (n+1)) (hc : d (scalars X) U (n+1) c = 0)
    (t : Fin (n+2) → ι) (x : X) (hx : x ∈ meet U t) (j : ι) (hj : x ∈ U j) :
    (∑ i : Fin (n+2), (-1 : ℤ)^i.val • ev c (Fin.cons j (t ∘ i.succAbove)) x) =
      ev c t x := by
  have e := ev_diff c _ x (cons_mem t hx hj)
  rw [hc,ev_of_mem _ _ (cons_mem t hx hj),Pi.zero_apply,map_zero,Fin.sum_univ_succ] at e
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    Finset.sum_neg_distrib,drop_insert,drop_insert_succ] at e
  rw [← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

end ExponentialSequence

end ANNS.ChapterII
