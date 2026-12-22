module

public import ANNS.ChapterIII.FiberPeriodicDistance
public import ANNS.ChapterIII.FiberPrimitiveCriterion

/-! # ANNS III.2.209. Fix a common base value in the degrees with trivial monodromy. -/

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

def centered (m : ℕ) (b : ℤ → I → X → ℂ) (i : I) (x : X) (n : ℤ) (j : I) (y : X) :=
  b n j y - if (m:ℤ) ∣ n then b n i x else 0

theorem centered_hol (i : I) (x : X) (m : ℕ) (h : ∀ n, Hol B U (b₀ n)) (n : ℤ) :
    Hol B U (centered m b₀ i x n) :=
  fun j y hy => (h n j y hy).sub analyticAt_const

theorem centered_eq (p : FiberExpansion.Normalized a m)
    (h : equationAt a n l (b₀ n)) (i : I) (x : X) :
    equationAt a n l (centered m b₀ i x n) := by
  intro j k y hj hk
  by_cases v : (m:ℤ) ∣ n
  · have f := p.power (dvd_neg.mpr v) j k y hj hk
    rw [centered,centered,← h j k y hj hk,f]
    ring
  simpa only [centered,v,↓reduceIte,sub_zero] using h j k y hj hk

theorem centered_zero (h : b₀ n = 0) (m : ℕ) (i : I) (x : X) : centered m b₀ i x n = 0 := by
  funext j y
  simp [centered,h]

theorem centered_at (v : (m:ℤ) ∣ n) (b : ℤ → I → X → ℂ) (i : I) (x : X) :
    centered m b i x n i x = 0 := by simp [centered,v]

theorem Shrink.primitive_anchor [ConnectedSpace X] (Q : Shrink U)
    (p : FiberExpansion.Normalized a m)
    (h : CoefficientsVanish B a A F₁) (hf : Pairwise B U A F₁) (r : Radial A) :
    ∃ b : ℤ → I → X → ℂ, (∀ n, Hol B U (b n)) ∧
      (∀ n, equationAt a n (coefficients A F₁ n) (b n)) ∧
      (0 ∈ A → ∀ n : ℕ, b (.negSucc n) = 0) ∧
      ∀ n : ℤ, (m:ℤ) ∣ n → ∃ i x, x ∈ Q.patch i ∧ b n (Q.tag i) x = 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := Q.member x
  obtain ⟨b,u,e,z⟩ := h.primitives hf r
  exact ⟨_,centered_hol (Q.tag i) x m u,fun n => centered_eq p (e n) _ _,
    fun v k => centered_zero (z v k) _ _ _,fun _ v => ⟨i,x,hi,centered_at v b _ _⟩⟩

end ANNS.ChapterIII.FiberExpansion.Overlap

