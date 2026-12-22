module

public import ANNS.ChapterIII.NegativeLeviDisc
public import ANNS.ChapterIII.PrescribedFrame
public import ANNS.ChapterIII.IntrinsicFunctions

/-! # ANNS III.2.149. Negative Levi directions in charts and discs entering a domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Concavity

open ComplexGeometry ComplexTangent Hypersurface Defining Set Metric Filter
open scoped ContDiff Topology ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X} {a : ComplexGeometry.Chart X} {U W : Opens X} {x : X} {f : X → ℂ}

/-- The open coordinate part of U in a chart, with no choice of a global definer. -/
def part (a : ComplexGeometry.Chart X) (U : Opens X) : Opens (H a.dim) :=
  ⟨a.e.target ∩ a.e.symm ⁻¹' (U : Set X), a.e.symm.isOpen_inter_preimage U.isOpen⟩

theorem frontier_inter_open {S T : Set X} (o : IsOpen S) (h : x ∈ S) :
    x ∈ frontier (S ∩ T) ↔ x ∈ frontier T := by
  have e : x ∈ closure (S ∩ T) ↔ x ∈ closure T := by
    refine ⟨fun i => closure_mono inter_subset_right i,fun i => ?_⟩
    exact mem_closure_iff_frequently.mpr
      (((mem_closure_iff_frequently.mp i).and_eventually (o.eventually_mem h)).mono
        (fun _ b => ⟨b.2,b.1⟩))
  simp only [frontier,interior_inter,o.interior_eq,Set.mem_sdiff,mem_inter_iff,e,h,true_and]

theorem part_frontier {z : H a.dim} (h : z ∈ a.e.target) :
    z ∈ frontier (part a U : Set _) ↔ a.e.symm z ∈ frontier (U : Set X) := by
  refine (frontier_inter_open a.e.open_target h).trans ?_
  have e := Set.ext_iff.mp (a.e.symm.preimage_frontier (U : Set X)) z
  simpa only [mem_inter_iff,OpenPartialHomeomorph.symm_source,h,true_and,mem_preimage]
    using e.symm

theorem chart_side (h : x ∈ a.e.source) {ρ : H a.dim → ℝ}
    (d : Defines (a.e.symm ⁻¹' frontier (U : Set X)) 2 ρ (a.e x))
    (s : ∀ᶠ y in 𝓝 x, y ∈ U ↔ ρ (a.e y) < 0) :
    Side (part a U) ρ (a.e x) := by
  have i := a.e.map_source h
  refine ⟨⟨(part_frontier i).mpr d.mem,d.regularity,?_,d.regular⟩,?_⟩
  · filter_upwards [a.e.open_target.mem_nhds i,d.zeroSet] with z hz he
    exact (part_frontier hz).trans he
  filter_upwards [a.e.open_target.mem_nhds i,(a.e.tendsto_symm h).eventually s] with z hz he
  change (_ ∧ a.e.symm z ∈ U) ↔ _
  rw [a.e.right_inv hz] at he
  exact (and_iff_right hz).trans he

theorem eigen_negative {n m : ℕ} {ρ : H n → ℝ} {p : H n} {r : Fin m → ℝ}
    (h : ContDiffAt ℝ 2 ρ p) (e : IsEigenlist ρ p r) {i : Fin m} (j : r i < 0) :
    ¬Semipositive ρ p := by
  obtain ⟨B,b,l⟩ := prescribed_frame h e
  intro k
  have u := k _ (b.mem i)
  change 0 ≤ gram ρ p B.col i i at u
  rw [l,Matrix.diagonal_apply_eq,Complex.zero_le_real] at u
  exact j.not_ge u

/-- A negative eigenvalue in a compatible chart at each boundary point. -/
def NegativeBoundary (A : Atlas X) (U : Opens X) : Prop :=
  ∀ x ∈ frontier (U : Set X), ∃ (a : ComplexGeometry.Chart X) (ρ : H a.dim → ℝ),
    A.Admits a ∧ x ∈ a.e.source ∧
    Defines (a.e.symm ⁻¹' frontier (U : Set X)) 2 ρ (a.e x) ∧
    (∀ᶠ y in 𝓝 x, y ∈ U ↔ ρ (a.e y) < 0) ∧
    ∃ (m : ℕ) (r : Fin m → ℝ), IsEigenlist ρ (a.e x) r ∧ ∃ i, r i < 0

/-- A disc germ tests the boundary from inside U. -/
def DiscBoundary (A : Atlas X) (U : Opens X) : Prop :=
  ∀ x ∈ frontier (U : Set X), ∃ (a : ComplexGeometry.Chart X) (F : ℂ → H a.dim),
    A.Admits a ∧ x ∈ a.e.source ∧ F 0 = a.e x ∧ AnalyticAt ℂ F 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → a.e.symm (F z) ∈ U

theorem NegativeBoundary.discs (h : NegativeBoundary A U) : DiscBoundary A U := by
  intro x b
  obtain ⟨a,ρ,k,c,d,s,_,_,e,i,j⟩ := h x b
  have r := chart_side c d s
  obtain ⟨F,ε,hF,h0,hε,he⟩ := r.negative_disc (eigen_negative r.smooth e j)
  refine ⟨a,F,k,c,h0,hF,?_⟩
  have ht : Tendsto F (𝓝 0) (𝓝 (a.e x)) := h0 ▸ hF.continuousAt.tendsto
  filter_upwards [he,ht.eventually r.sign] with z hz hi hne
  exact (hi.mpr (hz.trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hε)
    (sq_pos_of_pos (norm_pos_iff.mpr hne))))).2

end ANNS.ChapterIII.Cartan.Boundary.Concavity

