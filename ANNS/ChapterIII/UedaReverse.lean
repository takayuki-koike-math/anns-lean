module

public import ANNS.ChapterIII.UedaRepresentatives
public import ANNS.ChapterIII.UedaComparison

/-! # ANNS III.2.204. Reverse comparison for a sufficiently fine finite connected cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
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

open scoped Real

theorem reverse_distance [Fintype I] {hu : iSup U = ⊤}
    (hc : ∀ i, IsConnected (U i : Set X)) (rep : Represents hu)
    (e : Class X ℝ ≃ₗ[ℝ] E) {D : ℝ} (hD : Larger e.toLinearMap D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Edges U Torus) (ha : Closed a),
      distance U (transition a) ≤ K * quotientLength e.toLinearMap D (classOf hu a ha) := by
  obtain ⟨L,hL,p⟩ := rep.section e
  have hd := hD.pos
  let K := 2 * π * L + 2 / D
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hk,fun a ha => ?_⟩
  by_cases h : classOf hu a ha ∈ Set.range (onClass X turn)
  · rw [quotientLength,ite_eq_left h]
    obtain ⟨x,hx⟩ := h
    apply (div_le_iff₀' hk).mp
    refine le_csInf ⟨_,x,hx,rfl⟩ ?_
    rintro _ ⟨y,hy,rfl⟩
    apply (div_le_iff₀' hk).mpr
    obtain ⟨z,hz,hb⟩ := p y
    calc
      _ ≤ 2 * π * ‖z.val‖ := class_le_turn hu hc a ha z (by rw [hz,hy])
      _ ≤ 2 * π * (L * ‖e y‖) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2 * π * L * ‖e y‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (show 0 ≤ 2 / D by positivity)) (norm_nonneg (e y))
  rw [quotient_outside _ _ h]
  refine (distance_le (gauge_two (unitary a))).trans ?_
  exact (div_le_iff₀ hd).mp (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * π * L))

theorem equivalent [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
    (e : Class X ℝ ≃ₗ[ℝ] E) {D : ℝ} (hD : Larger e.toLinearMap D) :
    ∃ (J : Type) (_ : Fintype J) (V : J → Opens X) (hv : iSup V = ⊤) (L K : ℝ),
      (∀ j, IsConnected (V j : Set X)) ∧ Represents hv ∧ 0 < L ∧ 0 < K ∧
        ∀ (a : Edges V Torus) (ha : Closed a),
        quotientLength e.toLinearMap D (classOf hv a ha) ≤ L * distance V (transition a) ∧
        distance V (transition a) ≤ K * quotientLength e.toLinearMap D (classOf hv a ha) := by
  obtain ⟨J,f,V,hv,c,r⟩ := class_cover A
  obtain ⟨L,hL,l⟩ := compare_distance A hv hD
  obtain ⟨K,hK,k⟩ := reverse_distance c r e hD
  exact ⟨J,f,V,hv,L,K,c,r,hL,hK,fun a ha => ⟨l a ha,k a ha⟩⟩

end ANNS.ChapterIII.UedaEstimate.Cech
