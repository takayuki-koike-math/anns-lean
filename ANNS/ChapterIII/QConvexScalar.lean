module

public import ANNS.ChapterIII.QConvexGerms
public import ANNS.ChapterIII.LeviScalar
public import ANNS.ChapterIII.FlatConvexFunction
public import ANNS.ChapterIII.PshAlgebra

/-! # ANNS III.2.151. The Levi form on a prescribed plane after scalar composition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}

open Hypersurface OneOne Levi
open scoped ComplexConjugate

theorem Good.scale_add {a b : ℂ} {r : ℝ} (e : Good s a) (i : Good s (r : ℂ))
    (j : 0 ≤ b) : Good s (r • a + b) := by
  cases s with
  | strong =>
    obtain ⟨p,w⟩ := Complex.pos_iff.mp e
    exact add_pos_of_pos_of_nonneg (Complex.pos_iff.mpr (by
      rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,← w,mul_zero]
      exact ⟨mul_pos (Complex.zero_lt_real.mp i) p,rfl⟩)) j
  | weak =>
    obtain ⟨p,w⟩ := Complex.nonneg_iff.mp e
    exact add_nonneg (Complex.nonneg_iff.mpr (by
      rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,← w,mul_zero]
      exact ⟨mul_nonneg (Complex.zero_le_real.mp i) p,rfl⟩)) j

theorem rank_term (a : ℂ) {t : ℝ} (j : 0 ≤ t) : 0 ≤ t • (a * conj a) := by
  rw [Complex.mul_conj,Complex.real_smul,← Complex.ofReal_mul,Complex.zero_le_real]
  exact mul_nonneg j (Complex.normSq_nonneg _)

theorem on_plane_comp {χ : ℝ → ℝ} {P : Submodule ℂ (H n)} (d : ContDiffAt ℝ 2 f z)
    (e : OnPlane s (Strict.matrix f z) P) (c : ContDiffAt ℝ 2 χ (f z))
    (i : Good s (Complex.ofReal (deriv χ (f z)))) (j : 0 ≤ deriv (deriv χ) (f z)) :
    OnPlane s (Strict.matrix (χ ∘ f) z) P := by
  intro v hv p
  have m := Chain.chain_scalar d c v v
  rw [form,form,levi_matrix (smooth_lift (c.comp z d)),levi_matrix (smooth_lift d)] at m
  rw [Strict.matrix,m]
  exact (e _ hv p).scale_add i (rank_term _ j)

theorem Test.post {χ : ℝ → ℝ} (b : Test s q f z) (c : ContDiffAt ℝ 2 χ (f z))
    (i : Good s (Complex.ofReal (deriv χ (f z)))) (j : 0 ≤ deriv (deriv χ) (f z)) :
    Test s q (χ ∘ f) z := by
  obtain ⟨P,k,e⟩ := (Test.planes b.1).mp b
  exact (Test.planes (c.comp z b.1)).mpr ⟨P,k,on_plane_comp b.1 e c i j⟩

theorem At.post {χ : ℝ → ℝ} (b : At A s q u x) (c : ContDiff ℝ 2 χ)
    (i : ∀ t, Good s (Complex.ofReal (deriv χ t))) (j : ∀ t, 0 ≤ deriv (deriv χ) t) :
    At A s q (χ ∘ u) x :=
  Extends.map b χ (Q := ambient s q) fun _ _ _ p z hz =>
    (p z hz).post c.contDiffAt (i _) (j _)

theorem flatten_at (c : ℝ) (b : At A .weak q u x) :
    At A .weak q (Flatten.cut c ∘ u) x :=
  At.post b ((Flatten.smooth _).of_le (by simp))
    (fun t => Complex.zero_le_real.mpr (Flatten.first_nonneg _ t)) (Flatten.second_nonneg _)

theorem constant_at (a : Space.Patch A x) (p : 1 ≤ q) (t : ℝ) :
    At A .weak q (fun _ => t) x := by
  apply At.mono (q := 1) _ p
  exact at_weak_one.mpr ⟨a,univ,(fun _ => t),isOpen_univ,trivial,
    ⟨contDiffOn_const,Plurisubharmonic.constant univ (t : WithBot ℝ)⟩,EventuallyEq.rfl⟩

end ANNS.ChapterIII.QConvexity

