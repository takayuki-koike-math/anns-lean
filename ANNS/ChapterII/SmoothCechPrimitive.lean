module

public import ANNS.ChapterII.SmoothCechValues

/-! # ANNS II.3.87. Smooth primitive by a locally finite partition -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.SmoothExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {E : Type*} {X : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι : Type} {U : ι → Opens X} {n : ℕ}

variable (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) X Set.univ)
variable (hρ : ρ.IsSubordinate fun j ↦ (U j : Set X))

def average (c : A (scalars E X) U (n+1)) (t : Fin (n+1) → ι) (x : X) : ℂ :=
  ∑ j ∈ ρ.finsupport x, ρ j x • ev c (Fin.cons j t) x

include hρ in
theorem smooth_average (c : A (scalars E X) U (n+1)) (t : Fin (n+1) → ι)
    (x : X) (hx : x ∈ meet U t) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (average ρ c t) x := by
  have e : average ρ c t = fun y ↦ ∑ᶠ j, ρ j y • ev c (Fin.cons j t) y :=
    funext fun y ↦ ρ.sum_finsupport_smul_eq_finsum y (fun j ↦ ev c (Fin.cons j t))
  rw [e]
  exact ρ.contMDiffAt_finsum (g := fun j ↦ ev c (Fin.cons j t))
    (fun j hj ↦ ev_smooth _ _ (ExponentialSequence.cons_mem t hx (hρ j hj)))

include hρ in
def primitive (c : A (scalars E X) U (n+1)) : A (scalars E X) U n :=
  fun t ↦ ⟨fun x ↦ average ρ c t x.val,fun x ↦ contMDiffAt_subtype_iff.mpr
    (smooth_average ρ hρ c t x.val x.property)⟩

theorem inserted_eq (c : A (scalars E X) U (n+1)) (hc : d (scalars E X) U (n+1) c = 0)
    (t : Fin (n+2) → ι) (x : X) (hx : x ∈ meet U t) (j : ι) (hj : x ∈ U j) :
    (∑ i : Fin (n+2), (-1 : ℤ)^i.val • ev c (Fin.cons j (t ∘ i.succAbove)) x) =
      ev c t x := by
  have e := ev_diff c _ x (ExponentialSequence.cons_mem t hx hj)
  rw [hc,ev_of_mem _ _ (ExponentialSequence.cons_mem t hx hj),Pi.zero_apply,map_zero,Fin.sum_univ_succ] at e
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
    Finset.sum_neg_distrib,drop_insert,drop_insert_succ] at e
  rw [← sub_eq_add_neg] at e
  exact (sub_eq_zero.mp e.symm).symm

end ANNS.ChapterII.SmoothExponentialSequence
