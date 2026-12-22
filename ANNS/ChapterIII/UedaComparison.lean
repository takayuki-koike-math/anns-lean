module

public import ANNS.ChapterIII.UedaQuotientLength
public import ANNS.ChapterIII.UedaLinearEstimate

/-! # ANNS III.2.204. The uniform comparison from the frame distance to the quotient distance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
variable {φ : Class X ℝ →ₗ[ℝ] E} {D : ℝ}

include A in
theorem compare_bounds (hu : iSup U = ⊤) (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Edges U Torus) (ha : Closed a) (B : ℝ),
      GaugeBound U (transition a) B → quotientLength φ D (classOf hu a ha) ≤ K * B := by
  obtain ⟨L,hL,h⟩ := coordinates_bound A hu φ
  refine ⟨L + D,add_pos_of_nonneg_of_pos hL hD.pos,?_⟩
  intro a ha B d
  rcases le_total B 1 with hB|hB
  · obtain ⟨b,hb,e,s⟩ := small_transition hu ha d hB
    rw [← e]
    refine (quotient_le _ _ _).trans ((h b hb _ (div_nonneg d.1 (by norm_num)) s).trans ?_)
    exact mul_le_mul (le_add_of_nonneg_right hD.pos.le)
      (div_le_self d.1 (by norm_num)) (div_nonneg d.1 (by norm_num))
      (add_nonneg hL hD.pos.le)
  calc
    _ ≤ D := hD.bound _
    _ = D * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hL) hB zero_le_one (add_nonneg hL hD.pos.le)

include A in
theorem compare_distance (hu : iSup U = ⊤) (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Edges U Torus) (ha : Closed a),
      quotientLength φ D (classOf hu a ha) ≤ K * distance U (transition a) := by
  obtain ⟨K,hK,p⟩ := compare_bounds A hu hD
  refine ⟨K,hK,fun a ha => (div_le_iff₀' hK).mp ?_⟩
  exact le_csInf ⟨_,gauge_two (unitary a)⟩ fun B hB => (div_le_iff₀' hK).mpr (p a ha B hB)

include A in
theorem compare_refinement (Q : UedaEstimate.Refinement A U) (hu : iSup U = ⊤)
    (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Edges U Torus) (ha : Closed a) (B : ℝ),
      GaugeBound Q.patch (Q.pull (transition a)) B →
      quotientLength φ D (classOf hu a ha) ≤ K * B := by
  obtain ⟨K,hK,p⟩ := compare_bounds A (cover_total Q) hD
  refine ⟨K,hK,?_⟩
  intro a ha B d
  rw [← refine_class (coverRefinement Q) hu (cover_total Q) a ha]
  exact p _ _ B (gauge_refine Q d)

end ANNS.ChapterIII.UedaEstimate.Cech
