module

public import ANNS.ChapterIII.UedaDeficit

/-! # ANNS III.2.204. The distance to the identity computed with a fixed covering -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate

open Set Metric
set_option backward.defeqAttrib.useBackward true
open scoped Topology
variable {X J I : Type} [TopologicalSpace X] {U : J → Opens X}
variable {x y : X} {f : X → ℂ}

/-- The sign convention is tᵢⱼ fⱼ − fᵢ. No connectedness of a double overlap is needed. -/
def Unitary (U : J → Opens X) (t : J → J → X → ℂ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → ‖t i j x‖ = 1

def Residual (U : J → Opens X) (t : J → J → X → ℂ) (a : J → X → ℂ) (B : ℝ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → ‖t i j x * a j x - a i x‖ ≤ B

def GaugeBound (U : J → Opens X) (t : J → J → X → ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ a : J → ℂ, (∀ j, ‖a j‖ = 1) ∧ Residual U t (fun i _ => a i) B

/-- Formula (236), with the inner supremum expressed by its nonnegative upper bounds.
An empty overlap imposes no constraint. -/
def distance (U : J → Opens X) (t : J → J → X → ℂ) : ℝ :=
  sInf {B | GaugeBound U t B}

variable {t s : J → J → X → ℂ} {a : J → X → ℂ} {B : ℝ}

theorem distance_le (h : GaugeBound U t B) : distance U t ≤ B :=
  csInf_le ⟨0,fun _ hb => hb.1⟩ h

theorem gauge_two (h : Unitary U t) : GaugeBound U t 2 := by
  refine ⟨by norm_num,fun _ => 1,fun _ => norm_one,fun i j x hx hy => ?_⟩
  rw [mul_one]
  exact (norm_sub_le _ _).trans (by rw [h i j x hx hy,norm_one]; norm_num)

theorem distance_nonneg (h : Unitary U t) : 0 ≤ distance U t :=
  le_csInf ⟨_,gauge_two h⟩ (fun _ hb => hb.1)

theorem gauge_change (u : J → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (e : ∀ i j x, x ∈ U i → x ∈ U j → t i j x * u j = u i * s i j x)
    (hs : GaugeBound U s B) : GaugeBound U t B := by
  obtain ⟨hb,v,hv,k⟩ := hs
  refine ⟨hb,fun i => u i * v i,fun j => by rw [norm_mul,hu,hv,one_mul],?_⟩
  intro i j x hx hy
  rw [← mul_assoc,e i j x hx hy,mul_assoc,← mul_sub,norm_mul,hu,one_mul]
  exact k i j x hx hy

theorem gauge_equiv (u : J → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (e : ∀ i j x, x ∈ U i → x ∈ U j → t i j x * u j = u i * s i j x) :
    GaugeBound U t B ↔ GaugeBound U s B := by
  refine ⟨gauge_change (fun i => (u i)⁻¹) (fun i => by rw [norm_inv,hu,inv_one]) ?_,
    gauge_change u hu e⟩
  intro i j x hx hy
  have hn (i : J) : u i ≠ 0 := norm_ne_zero_iff.mp ((hu i).trans_ne one_ne_zero)
  rw [mul_comm (u i)⁻¹,← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff (hn j) (hn i),
    mul_comm (s i j x)]
  exact (e i j x hx hy).symm

theorem distance_invariant (u : J → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (e : ∀ i j x, x ∈ U i → x ∈ U j → t i j x * u j = u i * s i j x) :
    distance U t = distance U s := by
  unfold distance
  exact congrArg sInf (Set.ext fun _ => gauge_equiv u hu e)

theorem norm_compare (h : Unitary U t) (k : Residual U t a B)
    {i j : J} (hi : x ∈ U i) (hj : x ∈ U j) : ‖a i x‖ ≤ ‖a j x‖ + B := by
  have d := norm_sub_norm_le (a i x) (t i j x * a j x)
  rw [norm_sub_rev,norm_mul,h i j x hi hj,one_mul] at d
  linarith [k i j x hi hj]

end ANNS.ChapterIII.UedaEstimate
