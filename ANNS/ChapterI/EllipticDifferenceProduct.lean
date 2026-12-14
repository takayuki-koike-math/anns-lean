module

public import ANNS.ChapterI.EllipticDifferenceCoefficients

/-! # The discrete commutator costs one fewer difference

The induction splits off the rightmost difference. All terms with a
differenced coefficient multiply a translated shorter word of the input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

theorem delta_as_last (w : List (Fin n)) (i : Fin n) (F : ℕ → Chart n → ℂ) :
    quotients w (delta i F) = quotients (w++[i]) F := by
  rw [quotients_append]
  rfl

theorem difference_commutator (hU : IsOpen U) (hF : RegularFactor F)
    (w : List (Fin n)) (hG : ∀ z : List (Fin n),z.length < w.length →
      LocallyNull U (quotients z G)) :
    LocallyNull U (fun t x ↦ quotients w (fun s y ↦ F s y * G s y) t x -
      F t x * quotients w G t x) := by
  induction w using List.reverseRecOn generalizing F G with
  | nil =>
    simp only [quotients,sub_self]
    exact fun K _ _ ↦ Vanishes.zero K
  | append_singleton w i ih =>
    simp only [List.length_append,List.length_singleton] at hG
    have hg (z : List (Fin n)) (hz : z.length ≤ w.length) :
        LocallyNull U (quotients z (moves i G)) := by
      rw [quotients_moves]
      exact (hG z (by omega)).moves hU i
    have h₁ := ih (G := delta i G) hF fun z hz ↦ by
      rw [delta_as_last]
      exact hG _ (by rw [List.length_append,List.length_singleton]; omega)
    have h₂ := ih (hF.step i) fun z hz ↦ hg z hz.le
    have h₃ := (hg w le_rfl).mul_factor (hF.step i)
    refine ((h₁.add h₂).add h₃).congr ?_
    intro t x _
    simp only [quotients_append,show ∀ g : ℕ → Chart n → ℂ, quotients [i] g = delta i g
      from fun _ ↦ rfl,delta_mul,quotients_add]
    ring

theorem quotients_mul_null (hU : IsOpen U) (hF : RegularFactor F)
    (w : List (Fin n)) (hG : ∀ z : List (Fin n),z.length ≤ w.length →
      LocallyNull U (quotients z G)) :
    LocallyNull U (quotients w (fun t x ↦ F t x * G t x)) := by
  have h := difference_commutator (G := G) hU hF w (fun z hz ↦ hG z hz.le)
  exact (h.add ((hG w le_rfl).mul_factor hF)).congr fun _ _ _ ↦ sub_add_cancel _ _

end ANNS.EllipticLocal
