module

public import ANNS.ChapterIII.CupSample
public import ANNS.ChapterIII.CupLiftedSphere

/-! # Empty spheres in limits of active sites

The second-order tolerance of an active site tends to zero after scaling.
A new label tying the limiting radius would produce too many independent
lifted vectors in the given subspace. The centers need not lie in the set
from which the samples are drawn.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

open Set Function Filter
open scoped Classical Topology

namespace ANNS.ChapterIII.IntersectionCup.Sample
open NetPacking Figure

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set E} {p : ℕ} {δ : ℝ}

section Scale
variable {t : ℝ} (B : Sample S p δ t)

theorem scaled_norm (x a : E) :
    ‖t⁻¹ • (B.f a - x)‖ = dist (B.f a) x / t := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr B.pos.le),
    ← div_eq_inv_mul,← dist_eq_norm]

theorem active_scaled_lt {x a : E} (ha : B.Active x a) :
    ‖t⁻¹ • (B.f a - x)‖ < 2 := by
  rw [B.scaled_norm,div_lt_iff₀ B.pos]
  exact ha.2.1

theorem active_scaled_le {x a b : E} (ha : B.Active x a) (hb : b ∈ B.P) :
    ‖t⁻¹ • (B.f a - x)‖ ≤ ‖t⁻¹ • (B.f b - x)‖ + t := by
  have h := div_le_div_of_nonneg_right (ha.2.2 b hb).le B.pos.le
  rw [add_div,sq,mul_div_cancel_right₀ _ B.pos.ne'] at h
  rw [B.scaled_norm,B.scaled_norm]
  exact h

theorem dist_of_scaled_lt {x a : E} (ha : a ∈ B.P) (h : ‖t⁻¹ • (B.f a - x)‖ < 3) :
    dist a x ≤ 6 * t := by
  rw [B.scaled_norm,div_lt_iff₀ B.pos] at h
  exact (dist_triangle a (B.f a) x).trans (by linarith [B.close a ha,B.pos])

end Scale

variable {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ}
  (B : ∀ i, Sample S p δ (t i)) {x y : ι → E} {z : E}

theorem active_limit_le_two {b : ι → E} {w : E}
    (hb : ∀ᶠ i in l, (B i).Active (x i) (b i))
    (hw : Tendsto (fun i => (t i)⁻¹ • ((B i).f (b i) - x i)) l (𝓝 w)) :
    ‖w‖ ≤ 2 := by
  apply le_of_tendsto hw.norm
  filter_upwards [hb] with i hi
  exact ((B i).active_scaled_lt hi).le

/-- Every active label becomes genuinely nearest in the scaled limit. -/
theorem active_limit_min (ht0 : Tendsto t l (𝓝 0)) {b : ι → E} {w : E}
    (hb : ∀ᶠ i in l, (B i).Active (x i) (b i))
    (hw : Tendsto (fun i => (t i)⁻¹ • ((B i).f (b i) - x i)) l (𝓝 w))
    (hy : ∀ᶠ i in l, y i ∈ (B i).P)
    (hz : Tendsto (fun i => (t i)⁻¹ • ((B i).f (y i) - x i)) l (𝓝 z)) :
    ‖w‖ ≤ ‖z‖ := by
  have h := hz.norm.add ht0
  rw [add_zero] at h
  apply le_of_tendsto_of_tendsto hw.norm h
  filter_upwards [hb,hy] with i hi hj
  exact (B i).active_scaled_le hi hj

variable {v : ι → Fin (p+1) → E} {u : Fin (p+1) → E}

theorem active_limit_le (ht0 : Tendsto t l (𝓝 0))
    (hv : ∀ᶠ i in l, Injective (v i) ∧ ∀ j, (B i).Active (x i) (v i j))
    (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - x i)) l (𝓝 (u j)))
    (hy : ∀ᶠ i in l, y i ∈ (B i).P)
    (hz : Tendsto (fun i => (t i)⁻¹ • ((B i).f (y i) - x i)) l (𝓝 z)) :
    ‖u 0‖ ≤ ‖z‖ :=
  active_limit_min B ht0 (b := fun i => v i 0) (hv.mono fun _ h => h.2 0) (hu 0) hy hz

variable [FiniteDimensional ℝ E]

/-- Nearness of all limiting points suffices for the diameter assumption on
the original labels. No activity hypothesis is needed in this step. -/
theorem independent_of_limit_le_two {J : Type*} [Fintype J] {v : ι → J → E} {u : J → E}
    (hδ : 0 < δ) (hJ : Fintype.card J ≤ p+2)
    (hv : ∀ᶠ i in l, Injective (v i) ∧ ∀ j, v i j ∈ (B i).P)
    (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - x i)) l (𝓝 (u j)))
    (hbound : ∀ j, ‖u j‖ ≤ 2) :
    LinearIndependent ℝ (fun j => lift (u j)) := by
  refine linearIndependent_lift_limit (t := t) (P := fun i => (B i).P) (f := fun i => (B i).f)
    (v := v) (a := x) (p := p) (Eventually.of_forall fun i => (B i).pos) hδ
    (Eventually.of_forall fun i => ⟨(B i).close,(B i).separate⟩) hJ ?_ hu
  have hnear : ∀ᶠ i in l, ∀ j, ‖(t i)⁻¹ • ((B i).f (v i j) - x i)‖ < 3 :=
    eventually_all.mpr fun j => (hu j).norm.eventually
      (gt_mem_nhds ((hbound j).trans_lt (by norm_num)))
  filter_upwards [hv,hnear] with i hi hn
  refine ⟨hi.2,hi.1,?_⟩
  intro j k
  have hj := (B i).dist_of_scaled_lt (hi.2 j) (hn j)
  have hk := (B i).dist_of_scaled_lt (hi.2 k) (hn k)
  rw [dist_comm] at hk
  exact (dist_triangle _ (x i) _).trans (by linarith)

theorem active_limit (ht0 : Tendsto t l (𝓝 0)) (hδ : 0 < δ)
    (hv : ∀ᶠ i in l, Injective (v i) ∧ ∀ j, (B i).Active (x i) (v i j))
    (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - x i)) l (𝓝 (u j))) :
    (∀ j, ‖u j‖ = ‖u 0‖) ∧ LinearIndependent ℝ (fun j => lift (u j)) := by
  have ha (j) : ∀ᶠ i in l, (B i).Active (x i) (v i j) := hv.mono fun _ h => h.2 j
  have hle (j k) : ‖u j‖ ≤ ‖u k‖ :=
    active_limit_min B ht0 (b := fun i => v i j) (y := fun i => v i k)
      (ha j) (hu j) ((ha k).mono fun _ h => h.1) (hu k)
  refine ⟨fun j => le_antisymm (hle j 0) (hle 0 j),?_⟩
  exact independent_of_limit_le_two B (x := x) (v := v) hδ
    (by rw [Fintype.card_fin]; omega)
    (hv.mono fun _ h => ⟨h.1,fun j => (h.2 j).1⟩) hu
    (fun j => active_limit_le_two B (b := fun i => v i j) (ha j) (hu j))

/-- A new label fixed by the same rank-bounded map must lie strictly
outside the limiting sphere. -/
theorem active_limit_lt (ht0 : Tendsto t l (𝓝 0)) (hδ : 0 < δ)
    (hv : ∀ᶠ i in l, Injective (v i) ∧ ∀ j, (B i).Active (x i) (v i j))
    (hu : ∀ j, Tendsto (fun i => (t i)⁻¹ • ((B i).f (v i j) - x i)) l (𝓝 (u j)))
    (hy : ∀ᶠ i in l, y i ∈ (B i).P)
    (hz : Tendsto (fun i => (t i)⁻¹ • ((B i).f (y i) - x i)) l (𝓝 z))
    (hnew : ∀ᶠ i in l, y i ∉ Set.range (v i))
    (D : E →L[ℝ] E) (hrank : Module.finrank ℝ (LinearMap.range D.toLinearMap) ≤ p)
    (hfix : ∀ j, D (u j) = u j) (hfixz : D z = z) :
    ‖u 0‖ < ‖z‖ := by
  refine lt_of_le_of_ne (active_limit_le B ht0 hv hu hy hz) ?_
  intro he
  let w : Fin (p+2) → E := Fin.cons z u
  let q : ι → Fin (p+2) → E := fun i => Fin.cons (y i) (v i)
  have hn := (active_limit B ht0 hδ hv hu).1
  have hw (j) : ‖w j‖ = ‖u 0‖ := Fin.cases he.symm hn j
  have hf (j) : D (w j) = w j := Fin.cases hfixz hfix j
  have hb : ‖u 0‖ ≤ 2 := active_limit_le_two B (b := fun i => v i 0)
    (hv.mono fun _ h => h.2 0) (hu 0)
  apply not_linearIndependent_lift_of_rank hw D hf hrank
  refine independent_of_limit_le_two B (l := l) (v := q) (u := w) (x := x) hδ
    (by rw [Fintype.card_fin]) ?_ ?_
    (fun j => (hw j).le.trans hb)
  · filter_upwards [hv,hy,hnew] with i hi hm hne
    refine ⟨?_,fun j => Fin.cases hm (fun k => (hi.2 k).1) j⟩
    intro j k h
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => rfl
      | succ k => exact (hne ⟨k,h.symm⟩).elim
    | succ j =>
      cases k using Fin.cases with
      | zero => exact (hne ⟨j,h⟩).elim
      | succ k => exact congrArg Fin.succ (hi.1 h)
  · intro j
    exact Fin.cases hz hu j

end ANNS.ChapterIII.IntersectionCup.Sample
