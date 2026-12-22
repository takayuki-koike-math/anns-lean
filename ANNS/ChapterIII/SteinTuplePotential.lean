module

public import ANNS.ChapterIII.RossiSublevels
public import Oka.ShellCoordinates
public import Oka.SteinFactorPresentation

/-! # ANNS III.2.157. Strictly plurisubharmonic potentials from global holomorphic coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1380000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter ComplexTangent Plurisubharmonic Plurisubharmonic.Space
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert Oka.Transfer
open Strict ANNS.RegularizedMax
variable {X I J : Type} [TopologicalSpace X] {A : Functions X}
variable {x : X} {v w : X → ℝ} {K L : Set X}
variable [Fintype I] [Fintype J] {s : I → A.Global}
variable {E : ShellTower A} {n : ℕ}

def tupleNorm (s : I → A.Global) (x : X) : ℝ := ∑ i, ‖A.val (s i) x‖ ^ 2

theorem tupleNorm_nonneg (s : I → A.Global) (x : X) : 0 ≤ tupleNorm s x :=
  Finset.sum_nonneg (fun _ _ => _root_.sq_nonneg _)

theorem tupleNorm_continuous (s : I → A.Global) : Continuous (tupleNorm s) :=
  continuous_finsetSum _ (fun i _ => (A.continuous (s i)).norm.pow 2)

/-- A possibly varying number of local embedding coordinates suffices. -/
theorem tupleNorm_positive (a : IsStein A) (r : Ready s K) (hx : x ∈ K) :
    PositiveAt A (tupleNorm s) x := by
  let e := Fintype.equivFin I
  let t := s ∘ e.symm
  have b : Ready t K := r.more e (by intro i; simp [t])
  obtain ⟨U,u,d⟩ := b.2 x hx
  let p : Plurisubharmonic.Space.Patch A x :=
    ⟨U,u,_,A.tuple t,SteinFactor.presentation d a⟩
  have h : tupleNorm s =ᶠ[𝓝 x] distanceSq (0 : H (Fintype.card I)) ∘ p.j := by
    apply Filter.Eventually.of_forall
    intro y
    change ∑ i, ‖A.val (s i) y‖ ^ 2 = distanceSq 0 (A.tuple t y)
    unfold distanceSq Strict.square
    rw [sub_zero]
    exact (e.symm.sum_comp (fun i => ‖A.val (s i) y‖ ^ 2)).symm
  refine ⟨⟨p,univ,distanceSq 0,isOpen_univ,trivial,(distance_smooth 0).contDiffOn,h⟩,
    ⟨p,univ,distanceSq 0,isOpen_univ,trivial,⟨?_,fun y _ => distance_strict 0 y⟩,h⟩⟩
  exact ((distance_smooth 0).of_le (by simp)).contDiffOn

theorem tupleNorm_sum (s : I → A.Global) (t : J → A.Global) (x : X) :
    tupleNorm (Sum.elim s t) x = tupleNorm s x + tupleNorm t x :=
  Fintype.sum_sum_type _

def peakPowers (P : Piece A) (m : ℕ) (i : P.I) : A.Global :=
  if P.r i = 1/4 then P.s i ^ m else 0

theorem peakPowers_value (P : Piece A) (m : ℕ) (i : P.I) (x : X) :
    ‖A.val (peakPowers P m i) x‖ =
      if P.r i = 1/4 then ‖A.val (P.s i) x‖ ^ m else 0 := by
  unfold peakPowers Functions.val
  split <;> simp only [map_pow,norm_pow,map_zero,norm_zero]

theorem peakPowers_bound (P : Piece A) (m : ℕ) (hx : x ∈ P.inner) :
    tupleNorm (peakPowers P m) x ≤ Fintype.card P.I := by
  have c (i : P.I) : ‖A.val (peakPowers P m i) x‖ ≤ 1 := by
    rw [peakPowers_value]
    split
    next e =>
      have u := hx.2 i
      rw [Metric.mem_ball,Pi.zero_apply,dist_zero_right,e] at u
      exact pow_le_one₀ (norm_nonneg _) (u.le.trans (by norm_num))
    exact zero_le_one
  have l (i : P.I) (_ : i ∈ Finset.univ) : ‖A.val (peakPowers P m i) x‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (c i)
  simpa [tupleNorm] using Finset.sum_le_sum l

theorem peakPowers_growth (P : Piece A) (m : ℕ) (b : P.Protects L) (hx : x ∈ L) :
    (6 : ℝ) ^ m ≤ tupleNorm (peakPowers P m) x := by
  obtain ⟨i,r,u⟩ := b x hx
  have e : (6 : ℝ) ^ m ≤ ‖A.val (peakPowers P m i) x‖ := by
    rw [peakPowers_value,ite_eq_left r]
    exact pow_le_pow_left₀ (by norm_num) u.le m
  have l : 1 ≤ ‖A.val (peakPowers P m i) x‖ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6)).trans e
  exact e.trans ((le_self_pow₀ l (by decide : 2 ≠ 0)).trans
    (Finset.single_le_sum (f := fun j => ‖A.val (peakPowers P m j) x‖ ^ 2)
      (fun j _ => _root_.sq_nonneg _) (Finset.mem_univ i)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

