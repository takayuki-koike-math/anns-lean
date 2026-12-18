module

public import ANNS.ChapterIII.LeviOuterTerm

/-! # ANNS III.2.85. Both summands are nonnegative. A positive sum of partials preserves strict plurisubharmonicity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

theorem coeff_nonneg (ho : IsOpen D₀) (hq : ContDiffOn ℝ 2 q D₀) (hm : MonotoneOn q D₀)
    (hp : p ∈ D₀) (i : Fin m) : 0 ≤ coeff q p i := by
  apply ray_nonneg ho hm p hp ((hq.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp))
  intro s t h j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis,Pi.single_apply]
  split <;> simp [h]

theorem weighted_nonneg (hh : ∀ i,0 ≤ coeff q (G x) i)
    (hp : ∀ i,(matrix (component G i) x).PosSemidef) : (weighted q G x).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ ↦ (hp i).smul (hh i)

theorem weighted_pos (hh : ∀ i,0 ≤ coeff q (G x) i)
    (hs : 0 < ∑ i,coeff q (G x) i) (hp : ∀ i,(matrix (component G i) x).PosDef) :
    (weighted q G x).PosDef := by
  obtain ⟨i,hi⟩ : ∃ i,0 < coeff q (G x) i := by
    by_contra! h
    exact hs.not_ge (Finset.sum_nonpos fun i _ ↦ h i)
  unfold weighted
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact ((hp i).smul hi).add_posSemidef
    (Matrix.posSemidef_sum _ fun j _ ↦ (hp j).posSemidef.smul (hh j))

theorem psh_multi (hu : IsOpen U) (hg : ContDiffOn ℝ 2 G U)
    (hp : ∀ i,Psh U (Plane.ofReal (component G i)))
    (ho : IsOpen D₀) (hq : ContDiffOn ℝ 2 q D₀) (hc : ConvexOn ℝ D₀ q)
    (hm : MonotoneOn q D₀) (hs : MapsTo G U D₀) :
    Psh U (Plane.ofReal (q ∘ G)) := by
  apply (proposition_2_81 hu (hq.comp hg hs)).mpr
  intro x hx
  change (matrix (q ∘ G) x).PosSemidef
  rw [multi_pull (hg.contDiffAt (hu.mem_nhds hx)) (hq.contDiffAt (ho.mem_nhds (hs hx)))]
  refine (weighted_nonneg (coeff_nonneg ho hq hm (hs hx)) ?_).add
    (outer_matrix_nonneg ho hq hc (hs hx))
  exact fun i ↦ (proposition_2_81 hu (contDiffOn_pi.mp hg i)).mp (hp i) x hx

theorem strict_multi (hu : IsOpen U) (hg : ContDiffOn ℝ 2 G U)
    (hp : ∀ i,StrictOn U (Plane.ofReal (component G i)))
    (ho : IsOpen D₀) (hq : ContDiffOn ℝ 2 q D₀) (hc : ConvexOn ℝ D₀ q)
    (hm : MonotoneOn q D₀) (hs : MapsTo G U D₀)
    (hh : ∀ x ∈ U, 0 < ∑ i,coeff q (G x) i) :
    StrictOn U (Plane.ofReal (q ∘ G)) := by
  apply (strict_iff hu (hq.comp hg hs)).mpr
  intro x hx
  rw [multi_pull (hg.contDiffAt (hu.mem_nhds hx)) (hq.contDiffAt (ho.mem_nhds (hs hx)))]
  exact (weighted_pos (coeff_nonneg ho hq hm (hs hx)) (hh x hx)
    (fun i ↦ (strict_iff hu (contDiffOn_pi.mp hg i)).mp (hp i) x hx)).add_posSemidef
    (outer_matrix_nonneg ho hq hc (hs hx))

end ANNS.ChapterIII.Plurisubharmonic.Chain
