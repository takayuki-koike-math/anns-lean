module

public import ANNS.ChapterI.EllipticLeadingTerm

/-! # Differentiated cutoff identity for a variable-coefficient system

Modulo locally L²-null terms, applying a word of derivatives to the
localized output leaves the principal system applied to the corresponding
word of the localized input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

variable {n r m k l : ℕ} {K U : Set (Chart n)} {A : Coefficients n r m}
    {F : Fin r → ℕ → Chart n → ℂ} {c : Chart n → ℂ}

abbrev FullIndex (n r m : ℕ) := JetIndex n m × Fin r

def term (A : Coefficients n r m) (c : Chart n → ℂ) (f : Fin r → Chart n → ℂ) (a : Fin r)
    (z : FullIndex n r m) (x : Chart n) : ℂ :=
  c x * (A z.1 x a z.2 * diff (canonicalWord z.1.2) (f z.2) x)

def leading (A : Coefficients n r m) (f : Fin r → Chart n → ℂ) (a : Fin r)
    (z : FullIndex n r m) (x : Chart n) : ℂ :=
  if z.1.1 = Fin.last m then A z.1 x a z.2 * diff (canonicalWord z.1.2) (f z.2) x else 0

theorem leading_sum (f : Fin r → Chart n → ℂ) (a : Fin r) (x : Chart n) :
    (∑ z : FullIndex n r m, leading A f a z x) = principal A f a x := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma,leading,principal,entry]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp only [ite_true]
    rfl
  · intro j _ hj
    simp [hj]
  · simp

theorem term_sum (c : Chart n → ℂ) (f : Fin r → Chart n → ℂ) (a : Fin r) (x : Chart n) :
    (∑ z : FullIndex n r m, term A c f a z x) =
      c x * applyOperator A (fun y b ↦ f b y) x a := by
  simp only [Fintype.sum_prod_type,term,applyOperator,Finset.mul_sum]
  rfl

theorem system_commutator (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K)
    (hA : ∀ z a b, ContDiffOn ℝ ∞ (fun x ↦ A z x a b) U)
    (hc : ContDiffOn ℝ ∞ c U) (hf : ∀ b,NullJets U K l (F b))
    (w : List (Fin n)) (hl : w.length + m ≤ l+1) (a : Fin r) :
    Vanishes K (fun t x ↦
      diff w (fun y ↦ c y * applyOperator A (fun z b ↦ F b t z) y a) x -
      principal A (fun b ↦ diff w (fun y ↦ c y * F b t y)) a x) := by
  let f := fun t b ↦ F b t
  let g := fun t b ↦ diff w (fun y ↦ c y * F b t y)
  have h (z : FullIndex n r m) : Vanishes K (fun t x ↦ diff w (term A c (f t) a z) x -
      leading A (g t) a z x) :=
    filtered_term hU hs hK (hA z.1 a z.2) hc w z.1 (hf z.2) hl
  have ht (t : ℕ) (z : FullIndex n r m) : ContDiffOn ℝ ∞ (term A c (f t) a z) U :=
    hc.mul ((hA z.1 a z.2).mul (diff_smooth hU ((hf z.2).smooth t) _))
  refine (Vanishes.sum Finset.univ h).congr ?_
  intro t x hx
  dsimp only
  have he := diff_sum hU Finset.univ (ht t) w (hs hx)
  dsimp only at he
  rw [Finset.sum_sub_distrib,leading_sum,← he]
  simp only [term_sum]
  rfl

end ANNS.EllipticLocal
