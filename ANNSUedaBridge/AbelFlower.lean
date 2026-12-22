module

public import ANNSUedaBridge.AbelRay

/-! # ANNS III.3.16. All k petals at a common cutoff, with injective Fatou coordinates. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

/-- A common half-plane cutoff with all k disjoint attracting petals and their
injective Abel coordinates. -/
structure Flower (F : ℂ → ℂ) (k : ℕ) (a : ℂ) (U : Set ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  count : (directions k a).card = k
  sign : ∀ d ∈ directions k a, a*d^k = -((k:ℂ)⁻¹)
  inside : ∀ d ∈ directions k a, branch k d '' Half R ⊆ U
  rays : ∀ d ∈ directions k a, ∀ᶠ (t : ℝ) in 𝓝[>] 0, d * (t:ℂ) ∈ branch k d '' Half R
  disjoint : ∀ d ∈ directions k a, ∀ e ∈ directions k a, d ≠ e →
    Disjoint (branch k d '' Half R) (branch k e '' Half R)
  cover : ∀ z : ℂ, z ≠ 0 → (zeta k a z ∈ Half R ↔
    ∃ d ∈ directions k a, z ∈ branch k d '' Half R)
  petals : ∀ d ∈ directions k a, Petal F (branch k d '' Half R)
  abel : ∀ d ∈ directions k a, ∃ Φ, Coordinate F (branch k d '' Half R) Φ

theorem flowers (h : Parabolic F k a) {U : Set ℂ} (hu : U ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ R in atTop, Flower F k a U R := by
  have t : ∀ᶠ r in atTop, ∀ d ∈ directions k a,
      branch k d '' Half r ⊆ U ∧ Petal F (branch k d '' Half r) ∧
      ∃ Φ, Coordinate F (branch k d '' Half r) Φ := by
    apply (eventually_all_finite (directions k a).finite_toSet).mpr
    intro d hd
    obtain ⟨R,_,v⟩ := coordinate_on_ray h hd hu
    exact (eventually_ge_atTop R).mono fun _ => v _
  filter_upwards [eventually_gt_atTop 0,t] with r hr v
  have hk := h.positive
  exact ⟨hr,directions_card hk h.ne,fun _ => dir_sign hk h.ne,
    fun d hd => (v d hd).1,fun d _ => ray_inside hk d r,
    fun _ hd _ he u => branch_disjoint hk h.ne ((mem_directions hk).mp hd)
      ((mem_directions hk).mp he) u hr.le hr.le,
    fun _ => covering_sectors hk h.ne hr.le,fun d hd => (v d hd).2.1,fun d hd => (v d hd).2.2⟩

end Fatou
end
end ANNS.ChapterIII.Dynamics
