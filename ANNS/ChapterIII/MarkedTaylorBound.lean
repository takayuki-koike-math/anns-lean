module

public import ANNS.ChapterIII.MarkedTaylorNakayama

/-! # ANNS III.2.71–72. Multivariate finite Taylor remainder over a local complex algebra. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor

open Set IsLocalRing
open scoped Classical
open SurfaceDescent SurfaceDescent.Curve

variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {P : Ideal A}
    {I J : Ideal B} {ι : Type} [Fintype ι]
    {n m k : ℕ} {x y : A}

variable (w : Frame α P ι) (f g : A →+* B)

def additiveRemainder (n : ℕ) : A →+ B where
  toFun := remainder w f g n
  map_zero' := by
    have h := remainder_add w f g 0 0 n
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_add' := fun a b => remainder_add w f g a b n

variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]

theorem remainder_mem (w : Frame α (maximalIdeal A) ι)
    (c : Coeff α) (e : ∀ b, f (α b) = g (α b))
    (u : ∀ i, g (w.coord i) ∈ maximalIdeal B)
    (v : ∀ i, offset w f g i ∈ J) (n : ℕ) (a : A) :
    remainder w f g n a ∈ J ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    refine on_parameters c w.gen (additiveRemainder w f g (n+1))
      (fun b => remainder_const w f g e b n) ?_ a
    intro i y
    let L := Ideal.span (range (additiveRemainder w f g (n+1)))
    change remainder w f g (n+1) (w.coord i * y) ∈ J ^ (n+1) ⊔ maximalIdeal B * L
    rw [remainder_coord,pow_succ']
    exact Ideal.add_mem _
      (Ideal.mem_sup_right (Ideal.mul_mem_mul (u i)
        (show remainder w f g (n+1) y ∈ L from Ideal.subset_span ⟨y,rfl⟩)))
      (Ideal.mem_sup_left (Ideal.mul_mem_mul (v i) (ih y)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
