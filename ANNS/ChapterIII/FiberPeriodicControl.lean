module

public import ANNS.ChapterIII.FiberCenterPrimitive

/-! # ANNS III.2.209. Uniform bounds on all Laurent degrees for finite monodromy, including resonances. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1890000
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
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}
variable {m : ℕ} {i : I}

namespace Shrink

variable [CompactSpace X] [ConnectedSpace X] [T2Space X]
variable (Q : Shrink U) (hu : iSup U = ⊤) (ha : Closed a) (hm : 0 < m)
    (e : addOrderOf (classOf hu a ha) = m)

include hm e

theorem periodic_control
    (hf : Pairwise B U A F₁) (r : Radial A)
    (hb : ∀ n, Hol B U (b₀ n))
    (eq : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n))
    (z : ∀ n : ℤ, (m:ℤ) ∣ n → ∃ i x, x ∈ Q.patch i ∧ b₀ n (Q.tag i) x = 0) :
    Q.Controlled A (fun _ => 1) b₀ := by
  let c := classOf hu a ha
  obtain ⟨C,hC,c0⟩ := anchored B Q.member
  obtain ⟨K,hK,k⟩ := Q.estimate (coordinates B).larger hu ha hf r
  obtain ⟨L,hL,l⟩ := periodic_bound B c (e.symm ▸ hm)
  intro R hR
  obtain ⟨M,hM,d,t⟩ := k R hR
  refine ⟨max C (L*K) * M, mul_pos (hC.trans_le (le_max_left _ _)) hM,?_⟩
  intro n i x hi
  rw [one_mul, mul_assoc (max _ _)]
  have s := mul_nonneg hM.le (zpow_nonneg hR.1.le (-n))
  by_cases v : (m:ℤ) ∣ n
  · let g := fun i x => b₀ n (Q.tag i) x
    have b : Residual Q.patch (transition (Q.twisted a n)) g (M * R^(-n)) := by
      intro j l y hj hl
      unfold g
      rw [Q.factor a n j l y hj hl,eq n _ _ y (Q.inside j hj) (Q.inside l hl)]
      exact d n j l y hj hl
    exact (c0 _ g _ (unitary _) (fun j y hj => hb n _ y (Q.inside j hj))
      s b (z n v) i x hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) s)
  have a0 : ¬ (addOrderOf c:ℤ) ∣ n := by change ¬ (addOrderOf (classOf hu a ha):ℤ) ∣ n; rwa [e]
  have b := t n _ (hb n) (eq n) i x hi
  calc
    _ ≤ (L * distanceSequence B c n.natAbs) * ‖b₀ n (Q.tag i) x‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (l n a0)
    _ = L * (distanceSequence B c n.natAbs * ‖b₀ n (Q.tag i) x‖) := mul_assoc _ _ _
    _ ≤ L * (K*M*R^(-n)) := mul_le_mul_of_nonneg_left b hL.le
    _ = L*K*(M*R^(-n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) s

end Shrink

end ANNS.ChapterIII.FiberExpansion.Overlap
