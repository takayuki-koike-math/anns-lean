module

public import ANNS.ChapterIII.BumpFrechet
public import Oka.ConvexInterpolation

/-! # ANNS III.2.181. Finite interpolation sets and holomorphic hulls -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.Convexity
variable {D : Set X} (h : IsStein A)
include a h

theorem indicator_at (d : D.Finite) (i : x ∉ D) :
    ∃ u : A.Global, A.val u x = 1 ∧ ∀ y ∈ D, A.val u y = 0 := by
  have f := d.insert x
  obtain ⟨u,r⟩ := (interpolation_iff a).mp h _ f.isClosed f.isDiscrete
    (fun z => if z.val = x then 1 else 0)
  refine ⟨u,by simpa using r ⟨x,mem_insert x _⟩,fun y hy => ?_⟩
  have k : y ≠ x := by rintro rfl; contradiction
  simpa [k] using r ⟨y,mem_insert_of_mem _ hy⟩

/-- Adding finitely many points to a compact does not create other
    points in the holomorphic hull. -/
theorem hull_finite (k : IsCompact K) (d : D.Finite) :
    A.hull (K ∪ D) ⊆ A.hull K ∪ D := by
  intro x hx
  by_cases i : x ∈ D
  · exact Or.inr i
  obtain ⟨u,e,g⟩ := indicator_at a h d i
  rcases K.eq_empty_or_nonempty with rfl|l
  · have j := hx u 0 (by
      rintro y (hy|hy)
      · exact hy.elim
      rw [g y hy,norm_zero])
    norm_num [e] at j
  left
  obtain ⟨y,hy⟩ := l
  obtain ⟨C,m⟩ := k.exists_bound_of_continuousOn (A.continuous u).continuousOn
  have p := (norm_nonneg _).trans (m y hy)
  intro s t b
  by_contra! j
  have z := (norm_nonneg _).trans (b y hy)
  have q := lt_of_le_of_lt z j
  have w := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg z q.le)
    ((div_lt_one q).mpr j)
  obtain ⟨n,hn⟩ := ((w.const_mul C).eventually
    (gt_mem_nhds (show C * (0:ℝ) < 1 by simp))).exists
  have r (y : X) : ‖A.val (u * s^n) y‖ = ‖A.val u y‖ * ‖A.val s y‖^n := by
    simp only [Functions.val,map_mul,map_pow,norm_mul,norm_pow]
  have t₀ : ‖A.val (u * s^n) x‖ ≤ C * t^n := by
    apply hx
    rintro v (hv|hv)
    · rw [r]
      exact mul_le_mul (m _ hv) (pow_le_pow_left₀ (norm_nonneg _) (b v hv) _)
        (by positivity) p
    rw [r,g v hv,norm_zero,zero_mul]
    exact mul_nonneg p (pow_nonneg z _)
  rw [r,e,norm_one,one_mul] at t₀
  change C * (t / ‖A.val s x‖)^n < 1 at hn
  rw [div_pow,← mul_div_assoc,div_lt_one (by positivity)] at hn
  exact hn.not_ge t₀

end ANNS.ChapterIII.Bumping.Runge

