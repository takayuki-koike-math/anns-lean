module

public import ANNS.ChapterIII.LocalParametrization

/-! # ANNS III.2.96. Bounding the number of points by analytic generators. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

variable {I : Type} [Fintype I]

theorem separate_point {a : I → E} (ha : Injective a) (i : I) :
    ∃ f : E → ℂ, (∀ x, AnalyticAt ℂ f x) ∧ f (a i) = 1 ∧
      ∀ j, j ≠ i → f (a j) = 0 := by
  have hs (j : I) : ∃ L : E →L[ℂ] ℂ, j ≠ i → L (a i - a j) = 1 := by
    by_cases h : j = i
    · exact ⟨0,fun he => (he h).elim⟩
    obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℂ)
      (sub_ne_zero.mpr (ha.ne (Ne.symm h)))
    exact ⟨L,fun _ => hL⟩
  choose L hL using hs
  let F (j : I) (z : E) := L j (z - a j)
  refine ⟨∏ j ∈ Finset.univ.erase i, F j,?_,?_,?_⟩
  · exact fun z => Finset.analyticAt_prod _ fun j _ =>
      ((L j).analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  · rw [Finset.prod_apply]
    exact Finset.prod_eq_one fun j hj => hL j (Finset.mem_erase.mp hj).1
  intro j hj
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) (by simp [F])

theorem interpolate_points {a : I → E} (ha : Injective a) (b : I → ℂ) :
    ∃ f : E → ℂ, (∀ x, AnalyticAt ℂ f x) ∧ ∀ i, f (a i) = b i := by
  choose F hF he hz using separate_point ha
  let G (i : I) (z : E) := b i * F i z
  refine ⟨∑ i, G i,fun z => Finset.analyticAt_sum _ fun i _ =>
    analyticAt_const.mul (hF i z),?_⟩
  intro i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [G,he]
  · intro j _ h
    simp [G,hz j i h.symm]
  simp

def evaluation (G : Fin k → E → ℂ) (a : I → E) : (Fin k → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := ∑ j, v j * G j (a i)
  map_add' v w := by ext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c v := by ext i; simp [mul_assoc,Finset.mul_sum]

theorem point_bound {G : Fin k → E → ℂ} {a : I → E} (ha : Injective a)
    (hg : ∀ f : E → ℂ, (∀ z, AnalyticAt ℂ f z) →
      ∃ b : Fin k → ℂ, ∀ i, f (a i) = ∑ j, b j * G j (a i)) :
    Fintype.card I ≤ k := by
  have hs : Surjective (evaluation G a) := by
    intro c
    obtain ⟨f,hf,he⟩ := interpolate_points ha c
    obtain ⟨b,hb⟩ := hg f hf
    exact ⟨b,funext fun i => (hb i).symm.trans (he i)⟩
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective hs

end ANNS.ChapterIII.RegularIntegration

