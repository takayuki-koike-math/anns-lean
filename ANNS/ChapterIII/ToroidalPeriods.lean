module

public import ANNS.ChapterIII.ToroidalExponential

/-! # ANNS III.2.202. Three independent periods giving the existing suspension quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open Suspension.Punctured
abbrev Lattice := Index × ℤ
def generator (a : ℂ) (θ : ℝ) : E := (Complex.log a,θ * τ)
def periods (a : ℂ) (θ : ℝ) : Lattice →+ E where
  toFun k := per k.1 + k.2 • generator a θ
  map_zero' := by simp
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]; abel

variable (A : Windows a) (θ : ℝ)

theorem real_period (v : Lattice) :
    (periods a θ v).1.re = v.2 * Real.log ‖a‖ := by
  change ((v.1.1:ℂ)*τ + v.2 • Complex.log a).re = _
  simp [τ,Complex.log_re,zsmul_eq_mul,Complex.mul_re,Complex.mul_im]

include A in
theorem periods_injective : Injective (periods a θ) := by
  intro v w e
  have h := congrArg (fun z : E => z.1.re) e
  rw [real_period,real_period] at h
  have ht : v.2 = w.2 := by
    exact_mod_cast mul_right_cancel₀ (Real.log_pos A.large).ne' h
  exact Prod.ext (per_inj (add_right_cancel (b:=w.2 • generator a θ) (by
    change per v.1 + v.2 • generator a θ = per w.1 + w.2 • generator a θ at e
    rwa [ht] at e))) ht

include A in
theorem translate (y : E) (k : ℤ) :
    expPair (y + k • generator a θ) = iterate a (phase θ) k (expPair y) := by
  ext1
  · change Complex.exp (y.1 + k • Complex.log a) = a ^ k * _
    rw [Complex.exp_add,zsmul_eq_mul,Complex.exp_intCast_mul,Complex.exp_log A.nz,mul_comm]
    rfl
  · change Complex.exp (y.2 + k • ((θ:ℂ) * τ)) = phase θ ^ k * _
    rw [Complex.exp_add,zsmul_eq_mul,Complex.exp_intCast_mul,mul_comm]
    rfl

def proj (y : E) : M A (phase_norm θ) :=
  ontoDomain A (phase_norm θ) circular_star ⟨expPair y,exp_mem y⟩

theorem proj_surj : Surjective (proj A θ) := by
  intro v
  obtain ⟨z,rfl⟩ := (quotient_map A (phase_norm θ) circular_star).surjective v
  exact ⟨logPair z.val,congrArg (ontoDomain A (phase_norm θ) circular_star)
    (Subtype.ext (exp_log z.property))⟩

theorem proj_eq : proj A θ x = proj A θ y ↔ ∃ k : Lattice,y = x + periods a θ k := by
  unfold proj
  rw [orbit_iff]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨i,hi⟩ := exp_eq.mp (hk.symm.trans (translate A θ x k).symm)
    exact ⟨(i,k),hi.trans (by rw [add_assoc,add_comm (k • generator a θ)]; rfl)⟩
  rintro ⟨⟨i,k⟩,rfl⟩
  refine ⟨k,(translate A θ x k).symm.trans (exp_eq.mpr ⟨-i,?_⟩)⟩
  change x + k • generator a θ = x + (per i + k • generator a θ) + per (-i)
  rw [map_neg]; abel

theorem proj_period (x : E) (k : Lattice) : proj A θ (x + periods a θ k) = proj A θ x :=
  ((proj_eq A θ).mpr ⟨k,rfl⟩).symm

end ANNS.ChapterIII.Kazama.Toroidal
