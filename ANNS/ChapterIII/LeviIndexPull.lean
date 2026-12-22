module

public import ANNS.ChapterIII.LeviIndex
public import ANNS.ChapterIII.StrictDefect

/-! # ANNS III.2.150. Pullback of the q condition, with a correction in transverse directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent OneOne Hypersurface Sylvester Set Filter Matrix
open scoped ContDiff Topology Matrix ComplexConjugate ComplexOrder
variable {n m k q : ℕ} {A : Mat n} {P Q : Submodule ℂ (H n)}
open Module
open Plurisubharmonic Plurisubharmonic.Strict
variable {s : Strength} {f g : H m → ℝ} {x : H n} {F : H n → H m} {G : H m → H n}

theorem pass_one (a : A.IsHermitian) :
    Pass s 1 A ↔ OnPlane s A ⊤ := by
  rw [pass_iff a,Nat.add_sub_cancel]
  constructor
  · rintro ⟨P,hp,e⟩
    have j : P = ⊤ :=
      Submodule.eq_of_le_of_finrank_eq le_top (by rw [hp,finrank_top,dimension])
    rwa [j] at e
  exact fun e => ⟨⊤,by rw [finrank_top,dimension],e⟩

theorem pass_one_strong (a : A.IsHermitian) :
    Pass .strong 1 A ↔ A.PosDef := by
  rw [pass_one a]
  refine ⟨fun b => Matrix.PosDef.of_dotProduct_mulVec_pos a ?_,fun b v _ => h_positive b v⟩
  intro v hv
  have t : 0 < h A (star v) (star v) := b (star v) Submodule.mem_top (by simpa using hv)
  rwa [h_matrix,star_star] at t

theorem pass_one_weak (a : A.IsHermitian) :
    Pass .weak 1 A ↔ A.PosSemidef := by
  rw [pass_one a,← lines_iff_posSemidef a]
  exact ⟨fun b _ => b.nonneg Submodule.mem_top, fun b v _ _ => b v⟩

theorem comap_bound {W : Submodule ℂ (H m)} (L : H n →ₗ[ℂ] H m)
    (e : m + 1 ≤ finrank ℂ W + q) :
    n + 1 ≤ finrank ℂ (W.comap L) + q := by
  let T := W.mkQ.comp L
  have j := T.finrank_range_add_finrank_ker
  have i := T.range.finrank_le
  have l := W.finrank_quotient_add_finrank
  have d : T.ker = W.comap L := by rw [show T = W.mkQ.comp L from rfl,LinearMap.ker_comp,
    Submodule.ker_mkQ]
  rw [d,dimension] at j
  rw [dimension] at l
  omega

theorem weak_pull (d : ContDiffAt ℝ 2 f (F x)) (j : AnalyticAt ℂ F x)
    (e : Pass .weak q (matrix f (F x))) :
    Pass .weak q (matrix (f ∘ F) x) := by
  obtain ⟨W,b,c⟩ := (pass_iff_le (hermitian d)).mp e
  refine (pass_iff_le (hermitian (d.comp x (j.contDiffAt.restrict_scalars ℝ)))).mpr
    ⟨_,comap_bound (fderiv ℂ F x).toLinearMap b,?_⟩
  intro v hv _
  rw [pull_levi d j]
  exact c.nonneg hv

theorem immersion_pull (d : ContDiffAt ℝ 2 f (F x)) (j : AnalyticAt ℂ F x)
    (b : Function.Injective (fderiv ℂ F x)) (e : Pass s q (matrix f (F x))) :
    Pass s q (matrix (f ∘ F) x) := by
  obtain ⟨W,i,c⟩ := (pass_iff_le (hermitian d)).mp e
  refine (pass_iff_le (hermitian (d.comp x (j.contDiffAt.restrict_scalars ℝ)))).mpr
    ⟨_,comap_bound (fderiv ℂ F x).toLinearMap i,?_⟩
  intro v hv r
  rw [pull_levi d j]
  exact c _ hv (fun t => r (b (t.trans (map_zero _).symm)))

/-- The two lifts only need to be holomorphic at the points in question. -/
theorem corrected_pull (d : ContDiffAt ℝ 2 f (F x)) (j : AnalyticAt ℂ F x)
    (l : AnalyticAt ℂ G (F x)) (e : Pass s q (matrix f (F x))) :
    Pass s q (matrix ((f ∘ F) + square ∘ defect F G) x) := by
  have sd := defect_analytic j l
  have d₁ := d.comp x (j.contDiffAt.restrict_scalars ℝ)
  have d₂ := square_c2.contDiffAt.comp x (sd.contDiffAt.restrict_scalars ℝ)
  obtain ⟨W,i,c⟩ := (pass_iff_le (hermitian d)).mp e
  refine (pass_iff_le (hermitian (d₁.add d₂))).mpr
    ⟨_,comap_bound (fderiv ℂ F x).toLinearMap i,?_⟩
  intro v hv r
  have w : fderiv ℂ F x v ∈ W := hv
  change Good s (h (Strict.matrix ((f ∘ F) + square ∘ defect F G) x) v v)
  rw [matrix_add d₁ d₂,h_sum_matrix,Strict.matrix,Strict.matrix,pull_levi d j,pull_levi square_c2.contDiffAt sd]
  have p := square_positive (defect F G x)
  rcases defect_directions j l r with t|t
  · have b := h_semidef p.posSemidef (fderiv ℂ (defect F G) x v)
    cases s
    · exact add_pos_of_pos_of_nonneg (c _ w t) b
    exact add_nonneg (c.nonneg w) b
  exact Good.of_pos (add_pos_of_nonneg_of_pos (c.nonneg w) (h_positive p _ t))

end ANNS.ChapterIII.QConvexity

