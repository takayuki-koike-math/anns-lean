module

public import ANNS.ChapterIII.CupSecantCollision

/-! # A collision inside one affine simplex

Distinct parameters have distinct barycentric coordinates, including on
the boundary. Thus no lower bound on a barycentric coordinate is necessary.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology
open ANNS.SimplexCurrents

namespace ANNS.ChapterIII.IntersectionCup.Scaled
open SmoothRetract

variable {ι : Type} {l : Ultrafilter ι} {p : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : ι → E} {v w : ι → Fin (p+1) → E} {u z : Fin (p+1) → E} {t : ι → ℝ}
  {G : E → E} {x : E} {D : E →L[ℝ] E} {α β : ι → ModelSpace p}

theorem single_collision
    (ht : ∀ᶠ i in (l : Filter ι), 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) (l : Filter ι) (𝓝 (u j)))
    (hG : HasStrictFDerivAt G D x) (hfix : ∀ j, D (u j) = u j)
    (hy : Tendsto (fun i => blend (v i) (α i)) (l : Filter ι) (𝓝 x))
    (hy' : Tendsto (fun i => blend (v i) (β i)) (l : Filter ι) (𝓝 x))
    (he : ∀ᶠ i in (l : Filter ι), G (blend (v i) (α i)) = G (blend (v i) (β i)))
    (hne : ∀ᶠ i in (l : Filter ι), α i ≠ β i) :
    ∃ c : Fin (p+1) → ℝ, c ≠ 0 ∧ ∑ j, c j = 0 ∧ (∑ j, c j • u j) = 0 := by
  let c (i : ι) := barycentric p (α i) - barycentric p (β i)
  have hc : ∀ᶠ i in (l : Filter ι), c i ≠ 0 ∧ ∑ j, c i j = 0 ∧
      blend (v i) (α i) - blend (v i) (β i) = ∑ j, c i j • v i j := by
    filter_upwards [hne] with i hi
    refine ⟨sub_ne_zero.mpr ((barycentric_injective p).ne hi),?_,?_⟩
    · simp only [c,Pi.sub_apply,Finset.sum_sub_distrib,barycentric_sum,sub_self]
    · simp only [c,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,blend]
  obtain ⟨d,hd,hs,hu,_⟩ := collision ht hv hG hfix hy hy' he hc
  exact ⟨d,hd,hs,hu⟩

end ANNS.ChapterIII.IntersectionCup.Scaled
