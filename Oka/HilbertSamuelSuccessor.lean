module

public import Oka.HilbertSamuelMonomial

/-! Generation of consecutive graded pieces by the chosen generators of the ideal, with scalars restricted to the coefficient field. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
open Submodule
variable {d r n k : ℕ}
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {I : Ideal R} {x : Fin d → R} {w : Fin r → V}
variable [Module ℂ R] [Module ℂ V] [IsScalarTower ℂ R V]

theorem by_generators (l : Ideal.span (range x) = I) {B : Submodule R V}
    {Q : Submodule ℂ V} (p : ∀ i, ∀ y ∈ B, x i • y ∈ Q) :
    (I • B).restrictScalars ℂ ≤ Q := by
  intro z h
  change z ∈ I • B at h
  rw [← l] at h
  refine Submodule.smul_induction_on h ?_ (fun _ _ a b => Q.add_mem a b)
  intro c hc
  change c ∈ span R (range x) at hc
  induction hc using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact p i
  | zero => exact fun z _ => by rw [zero_smul]; exact Q.zero_mem
  | add a b _ _ u v =>
    intro y hy
    rw [add_smul]
    exact Q.add_mem (u y hy) (v y hy)
  | smul a b _ u =>
    intro y hy
    rw [smul_eq_mul,mul_comm,mul_smul]
    exact u _ (B.smul_mem a hy)

def rows (x : Fin d → R) (w : Fin r → V) (k : ℕ) :=
  span ℂ (column x w '' {t | deg t = k})

theorem next_row (x : Fin d → R) (w : Fin r → V) (k : ℕ) (i : Fin d) :
    (rows x w k).map (action (x i)) ≤ rows x w (k+1) := by
  rw [rows,Submodule.map_span]
  refine span_mono ?_
  rintro _ ⟨_,⟨t,e,rfl⟩,rfl⟩
  refine ⟨shift (Pi.single i 1) t,(shift_one i t).trans (congrArg (· + 1) e),?_⟩
  have b := column_shift x w (Pi.single i 1) t
  rw [value_one] at b
  exact b.symm

theorem successor (l : Ideal.span (range x) = I)
    (t : adic I V k ≤ rows x w k ⊔ adic I V (k+1)) :
    adic I V (k+1) ≤ rows x w (k+1) ⊔ adic I V (k+1+1) := by
  rw [adic,pow_succ',Submodule.mul_smul]
  apply by_generators l
  intro i y hy
  have b : x i ∈ I ^ 1 := by
    rw [pow_one,← l]
    exact Ideal.subset_span ⟨i,rfl⟩
  have a := sup_le_sup (next_row x w k i) (raise (V := V) b (k+1))
  rw [← Submodule.map_sup] at a
  exact a (Submodule.mem_map_of_mem (t hy))
end Oka.Grauert.HilbertSamuel
