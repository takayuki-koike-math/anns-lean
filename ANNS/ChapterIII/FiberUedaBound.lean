module

public import ANNS.ChapterIII.FiberDegreeDistance

/-! # ANNS III.2.206. Cauchy and Ueda estimates uniform in the signed degree (243) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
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

namespace Shrink

variable (Q : Shrink U)

def Controlled (Q : Shrink U) (A : Opens ℂ) (δ : ℕ → ℝ)
    (b : ℤ → I → X → ℂ) : Prop :=
  ∀ R, Radius A R → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℤ) (i : Q.Index) (x : X), x ∈ Q.patch i →
    δ n.natAbs * ‖b n (Q.tag i) x‖ ≤ C * R^(-n)

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem estimate (hd : Larger φ d) (hu : iSup U = ⊤) (ha : Closed a)
    (hf : Pairwise B U A F₁) (p : Radial A) :
    ∃ K : ℝ, 0 < K ∧ ∀ R, Radius A R → ∃ M : ℝ, 0 < M ∧
      (∀ (n : ℤ) (i j : Q.Index) (x : X), x ∈ Q.patch i → x ∈ Q.patch j →
        ‖coefficients A F₁ n (Q.tag i) (Q.tag j) x‖ ≤ M * R^(-n)) ∧
      ∀ (n : ℤ) (f : I → X → ℂ), Hol B U f → equationAt a n (coefficients A F₁ n) f →
        ∀ (i : Q.Index) (x : X), x ∈ Q.patch i →
          distances φ d (classOf hu a ha) n.natAbs * ‖f (Q.tag i) x‖ ≤ K * M * R^(-n) := by
  obtain ⟨K,hK,k⟩ := euclidean B Q.total hd
  refine ⟨K,hK,?_⟩
  intro R r
  obtain ⟨M,hM,h⟩ := Q.bound hf p r
  have b (n : ℤ) (i j : Q.Index) (x : X) (hi : x ∈ Q.patch i) (hj : x ∈ Q.patch j) :
      ‖coefficients A F₁ n (Q.tag i) (Q.tag j) x‖ ≤ M * R^(-n) :=
    p.bound (hf.fiber (Q.inside i hi) (Q.inside j hj)) r n (h i j x hi hj)
  refine ⟨M,hM,b,?_⟩
  intro n f hf' e i x hi
  let g (j : Q.Index) := f (Q.tag j)
  have m : 0 ≤ M * R^(-n) := mul_nonneg hM.le (zpow_nonneg r.1.le _)
  have s : Residual Q.patch (transition (Q.twisted a n)) g (M * R^(-n)) := by
    intro j l y hj hl
    unfold g
    rw [Q.factor a n j l y hj hl,e _ _ y (Q.inside j hj) (Q.inside l hl)]
    exact b n j l y hj hl
  obtain ⟨hs,ds⟩ := (residual_iff m).mp s
  obtain ⟨hb,t⟩ := k (Q.twisted a n) (Q.closed ha n) g
    (fun j y hy => hf' _ y (Q.inside j hy)) hs
  rw [Q.length hu ha] at t
  exact (mul_le_mul_of_nonneg_left (norm_le_sup hb hi) (distances_bound hd _ _).1).trans
    (t.trans ((mul_le_mul_of_nonneg_left ds hK.le).trans_eq (mul_assoc _ _ _).symm))

theorem control (hd : Larger φ d) (hu : iSup U = ⊤) (ha : Closed a)
    (hf : Pairwise B U A F₁) (p : Radial A)
    (hb : ∀ n, Hol B U (b₀ n)) (e : ∀ n, equationAt a n (coefficients A F₁ n) (b₀ n)) :
    Q.Controlled A (distances φ d (classOf hu a ha)) b₀ := by
  obtain ⟨K,hK,k⟩ := Q.estimate hd hu ha hf p
  intro R r
  obtain ⟨M,hM,_,s⟩ := k R r
  exact ⟨K*M,mul_pos hK hM,fun n => s n _ (hb n) (e n)⟩

end Shrink

end ANNS.ChapterIII.FiberExpansion.Overlap
