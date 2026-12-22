module

public import ANNS.ChapterIII.FiberScalarDegree
public import ANNS.ChapterIII.FiberBoundedEdges

/-! # ANNS III.2.209. Select the multiples of the order, with uniform Cauchy bounds on every compact part of each double overlap. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2340000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
open ComplexGeometry.AnalyticGeometry
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (S : IsComplexSpace B.object) {i j : I} {m : ℕ}
variable (r : Radial A) (q : Radial D)
variable (f : Cocycle B a A F₁) (t : Normalized a m)
variable {R : ℝ}

def selected (f : Cocycle B a A F₁) (t : Normalized a m) (n : ℤ) : Scalar.cycles B S U :=
  if d : (m : ℤ) ∣ n then degree S r f (untwisted_period t d) else 0

theorem selected_on (d : (m : ℤ) ∣ n) :
    selected S r f t n = degree S r f (untwisted_period t d) := by
  rw [selected,dite_eq_left d]

theorem selected_off (d : ¬ (m : ℤ) ∣ n) : selected S r f t n = 0 := by
  rw [selected,dite_eq_right d]

theorem selected_negative (hz : (0:ℂ) ∈ A) (hn : n < 0) : selected S r f t n = 0 := by
  by_cases d : (m : ℤ) ∣ n
  · rw [selected_on S r f t d]
    apply Scalar.ext_cycle
    intro i j x hi hj
    rw [degree_value S r _ _ hi hj,Scalar.entry_zero B S hi hj]
    exact r.negative (f.hol.fiber hi hj) hz hn
  exact selected_off S r f t d

theorem selected_bound (hR : Radius A R) (hi : x ∈ U i) (hj : x ∈ U j) (n : ℤ)
    {M : ℝ} (hp : 0 ≤ M) (h : ∀ w ∈ Loop R, ‖F₁ i j x w‖ ≤ M) :
    ‖Scalar.entry B S (selected S r f t n) i j x‖ ≤ M * R^(-n) := by
  by_cases d : (m : ℤ) ∣ n
  · rw [selected_on S r f t d,degree_value S r _ _ hi hj,coefficients,
      ← r.extract (f.hol.fiber hi hj) hR]
    exact coefficient_bound hR.1 n h
  rw [selected_off S r f t d,Scalar.entry_zero B S hi hj,norm_zero]
  exact mul_nonneg hp (zpow_nonneg hR.1.le _)

theorem scaled_bound (hR : Radius A R) :
    Scalar.BoundedEdges B S (fun n => (R:ℂ)^n • selected S r f t n) := by
  intro i j K k
  let L := Subtype.val '' K
  have s : IsCompact L := k.image continuous_subtypeVal
  have p : ContinuousOn (uncurry (F₁ i j)) (L ×ˢ Loop R) := by
    apply (f.hol i j).continuous.mono
    rintro ⟨x,w⟩ ⟨⟨y,_,e⟩,hw⟩
    exact ⟨e ▸ y.property,r.circle hR hw⟩
  obtain ⟨C,hC⟩ := (s.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn p
  let M := max C 0
  refine ⟨M,?_⟩
  intro n y hy
  have a := selected_bound S r f t hR y.property.1 y.property.2 n (le_max_right C 0)
    (fun w hw => (hC (y.val,w) ⟨⟨y,hy,rfl⟩,hw⟩).trans (le_max_left _ _))
  rw [← Scalar.entry_eq B S _ y.property.1 y.property.2,
    Scalar.entry_smul B S _ _ y.property.1 y.property.2,norm_mul,norm_zpow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR.1]
  refine (mul_le_mul_of_nonneg_left a (zpow_nonneg hR.1.le _)).trans_eq ?_
  rw [mul_left_comm,← zpow_add₀ hR.1.ne',add_neg_cancel,zpow_zero,mul_one]

end ANNS.ChapterIII.FiberExpansion.Overlap
