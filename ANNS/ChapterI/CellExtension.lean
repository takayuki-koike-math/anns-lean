module

public import ANNS.ChapterI.CellRetractions
public import ANNS.ChapterI.CellGluing

/-! # Constructing representations of a cell attachment
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


namespace Cylinder

variable {A X D Y G : Type*} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace D] [TopologicalSpace Y] [Group G] {f : C(A,X)} {g : C(A,D)}

open Space

/-- Two open patches with matching path values. -/
theorem two_patches {U V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (hc : ∀ x,x ∈ U ∨ x ∈ V) {w v : (I → X) → G} (hw : FlatOn U w) (hv' : FlatOn V v)
    (e : ∀ p : I → X,Continuous p → (∀ t,p t ∈ U) → (∀ t,p t ∈ V) → w p = v p) :
    ∃ u, FlatOn univ u ∧
      (∀ p : I → X, Continuous p → (∀ t,p t ∈ U) → u p = w p) ∧
      (∀ p : I → X, Continuous p → (∀ t,p t ∈ V) → u p = v p) := by
  let S : Bool → Set X := fun b ↦ if b then U else V
  let T : Bool → (I → X) → G := fun b ↦ if b then w else v
  have ho (i) : IsOpen (S i) := by cases i; exact hv; exact hu
  have hcov (x) : ∃ i,x ∈ S i := (hc x).elim (fun h ↦ ⟨true,h⟩) (fun h ↦ ⟨false,h⟩)
  have hflat (i) : FlatOn (S i) (T i) := by cases i;exact hv';exact hw
  have he (i j) (p : I → X) (hp : Continuous p)
      (h : ∀ t,p t ∈ S i) (h' : ∀ t,p t ∈ S j) : T i p = T j p := by
    cases i <;> cases j
    · rfl
    · exact (e p hp h' h).symm
    · exact e p hp h h'
    · rfl
  let H : Patches S G := ⟨ho,hcov,T,hflat,he⟩
  exact ⟨H.join,H.flat_join,fun _ ↦ H.local_join true,fun _ ↦ H.local_join false⟩

def weight (k : A → G) : Space f g → G
  | base _ | tip _ => 1
  | band a _ _ _ => k a

theorem weight_overlap (k : A → G) [Nonempty A] {z : Space f g}
    (hl : z ∈ L f g) (hr : z ∈ R f g) : weight k z = k (label z) := by
  cases z with
  | base _ => exact (hr rfl).elim
  | tip _ => exact (hl rfl).elim
  | band => rfl

theorem restrict_ray {w : (I → X) → G} {u : (I → Space f g) → G} (k : A → G)
    [Nonempty A] (hw : FlatOn univ w) (hu : FlatOn univ u)
    (hL : ∀ p,Continuous p → (∀ t,p t ∈ L f g) → u p = w (foot ∘ p))
    (hR : ∀ p,Continuous p → (∀ t,p t ∈ R f g) →
      u p = weight k (p 0) * 1 * (weight k (p 1))⁻¹) (a : A) :
    u (ray f g a) = k a := by
  have h₀ : (0 : I) < mid := by change (0 : ℝ) < 1/2;norm_num
  have h₁ : mid < 1 := by change (1/2 : ℝ) < 1;norm_num
  have left (s) : Icc.convexComb 0 mid s ≠ 1 :=
    ((Icc.convexComb_le h₀.le s).trans_lt h₁).ne
  have right (s) : Icc.convexComb mid 1 s ≠ 0 :=
    (h₀.trans_le (Icc.le_convexComb h₁.le s)).ne'
  have he : foot ∘ seg (ray f g a) 0 mid = fun _ ↦ f a := funext fun s ↦ foot_ray _ (left s)
  have e := hu.cut (continuous_ray a) (fun _ ↦ trivial) 0 mid 1
  rw [seg_full,hL _ (continuous_seg (continuous_ray _) _ _)
    (fun t ↦ (rayL _ _).mpr (left t)),he,hw.const _ trivial,
    hR _ (continuous_seg (continuous_ray _) _ _) (fun t ↦ (rayR _ _).mpr (right t)),
    seg_zero,seg_one,ray_one,ray_band a mid h₀.ne' h₁.ne] at e
  simpa [weight] using e.symm

/-- Extension criterion, including the case of a disconnected attaching space.
The values on rays are prescribed, not just their conjugacy classes. -/
theorem extend [Nonempty A] (f : C(A,X)) (g : C(A,D)) (k : A → G)
    {w : (I → X) → G} (hw : FlatOn univ w)
    (hk : ∀ p : I → A,Continuous p → w (f ∘ p) * k (p 1) = k (p 0)) :
    ∃ u : (I → Space f g) → G,FlatOn univ u ∧
      (∀ p : I → X, Continuous p → u (base ∘ p) = w p) ∧ ∀ a,u (ray f g a) = k a := by
  have h₁ := hw.pull (foot_cont (f := f) (g := g)) (fun _ _ ↦ trivial)
  have h₂ : FlatOn (R f g) (fun _ ↦ (1 : G)) :=
    ⟨fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩
  have he (p : I → Space f g) (hp : Continuous p) (hl : ∀ t,p t ∈ L f g)
      (hr : ∀ t,p t ∈ R f g) :
      w (foot ∘ p) = weight k (p 0) * 1 * (weight k (p 1))⁻¹ := by
    have hc : Continuous (label ∘ p) :=
      label_cont.comp_continuous hp (fun s ↦ ⟨hl s,hr s⟩)
    have e : foot ∘ p = f ∘ (label ∘ p) := funext fun s ↦ (overlaps (hl s) (hr s)).1
    rw [e,weight_overlap k (hl 0) (hr 0),weight_overlap k (hl 1) (hr 1),mul_one,
      eq_mul_inv_iff_mul_eq]
    exact hk _ hc
  obtain ⟨u,hu,hl,hr⟩ := two_patches openL openR cover h₁ (h₂.twist (weight k)) he
  refine ⟨u,hu,fun p hp ↦ ?_,restrict_ray k hw hu hl hr⟩
  exact hl _ (continuous_base.comp hp) (fun _ ↦ zero_ne_one)


end Cylinder

end ANNS.AlgebraicTopology.Cell
