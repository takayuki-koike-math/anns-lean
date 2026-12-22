module

public import ANNS.ChapterIII.JetApproximation

/-! # ANNS V.4.8. The error bound locally and uniformly on compact base patches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.NormalJet

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set
open scoped Topology ContDiff Manifold ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {n m k l : ℕ} {J : Type}
    {x : X} {z : S} {i j : J}
variable {f w : X → ℂ}

theorem Remainder.estimate (h : Remainder A w x k f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * ‖w y‖ ^ k := by
  induction h with
  | @smooth f hf =>
    refine ⟨‖f x‖ + 1,by positivity,?_⟩
    have hl := hf.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖f x‖ < ‖f x‖ + 1 by linarith))
    filter_upwards [hl] with y hy
    rw [pow_zero,mul_one]
    exact hy.le
  | step _ ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with y hy
    rw [norm_mul,pow_succ',mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  | add _ _ ih ig =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,g⟩ := ig
    refine ⟨C+D,add_pos hC hD,?_⟩
    filter_upwards [h,g] with y hy gy
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hy gy)
  | conjugate _ ih =>
    obtain ⟨C,hC,h⟩ := ih
    exact ⟨C,hC,h.mono fun y hy => by rwa [Complex.norm_conj]⟩
  | congr _ e ih =>
    obtain ⟨C,hC,h⟩ := ih
    exact ⟨C,hC,(h.and e).mono fun y hy => by rw [← hy.2]; exact hy.1⟩

theorem uniform_error {K : Set X} (hc : IsCompact K)
    (h : ∀ x ∈ K, Remainder A w x k f) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : Set X, IsOpen T ∧ K ⊆ T ∧
      ∀ y ∈ T, ‖f y‖ ≤ C * ‖w y‖ ^ k := by
  choose c hc' he using fun x : K => (h x.val x.property).estimate
  choose T ht ho hx using fun x : K => mem_nhds_iff.mp (he x)
  have hs : K ⊆ ⋃ x : K, T x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  obtain ⟨L,hL⟩ := hc.elim_finite_subcover T ho hs
  refine ⟨1 + ∑ x ∈ L, c x,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun x _ => (hc' x).le),⋃ x ∈ L, T x,
    isOpen_iUnion fun x => isOpen_iUnion fun _ => ho x,hL,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp hy
  have hcx : c x ≤ ∑ x ∈ L, c x :=
    Finset.single_le_sum (fun i _ => (hc' i).le) hx
  exact (ht x hxy).trans
    (mul_le_mul_of_nonneg_right (hcx.trans (le_add_of_nonneg_left zero_le_one)) (by positivity))

namespace Patches
variable {P : Patches A S J n} {B : IsSubmanifold A S} {ρ a : J → J → X → ℂ}
    {u : J → X → ℂ}

theorem Solution.uniform (h : P.Solution B ρ a k u)
    {K : Set S} (hc : IsCompact K) (hi : K ⊆ P.U i) (hj : K ⊆ P.U j) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : Set X, IsOpen T ∧ Subtype.val '' K ⊆ T ∧
      ∀ y ∈ T, ‖residual ρ a u i j y‖ ≤ C * ‖P.w i y‖ ^ (k+1) := by
  apply uniform_error (A := A) (hc.image continuous_subtypeVal)
  rintro _ ⟨z,hz,rfl⟩
  exact h.error i j z (hi hz) (hj hz)

end Patches

end ANNS.ChapterIII.NormalJet
