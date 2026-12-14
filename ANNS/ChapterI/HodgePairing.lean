module

public import ANNS.ChapterI.HodgeLocality
public import ANNS.ChapterI.HodgeReversal

/-! # Formal adjunction in coordinates without boundary terms

Smoothness is required only inside the given open set and just one factor is a compactly supported test.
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

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

namespace Op

variable {P : Op n m} {f g : Chart n → ℂ}


def TestIn (U : Set (Chart n)) (f : Chart n → ℂ) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ U

theorem TestIn.act {f : Chart n → ℂ} (h : TestIn U f) (P : Op n m) :
    TestIn U (P.act f) := ⟨P.compact h.1,(P.support f).trans h.2⟩

theorem pair_integrable (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : TestIn U f ∨ TestIn U g) : Integrable (fun y ↦ conj (f y) * g y) volume := by
  have hc : TestIn U (fun y ↦ conj (f y) * g y) := by
    rcases hs with h|h
    · exact ⟨(h.1.comp_left (g := conj) (by simp)).mul_right,
        tsupport_mul_subset_left.trans ((tsupport_comp_subset (g := conj) (map_zero _) f).trans h.2)⟩
    · exact ⟨h.1.mul_left,tsupport_mul_subset_right.trans h.2⟩
  exact (smooth_of_support hU ((Complex.conjCLE.contDiff.comp_contDiffOn hf).mul hg)
    hc.2).continuous.integrable_of_hasCompactSupport hc.1

theorem shift_local (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : TestIn U f) (i : Fin n) :
    testPair f (diff [i] g) = - testPair (diff [i] f) g := by
  obtain ⟨V,hV,hv,_,L,he,hl⟩ := smooth_window_extension hU hs.2 hs.1
  apply (starRingEnd ℂ).injective
  rw [testPair_flip,map_neg,testPair_flip,
    localized_pair (Eventually.of_forall (fun _ hy ↦ diff_congr hV (he g) [i] hy)) hv,
    localized_pair (Eventually.of_forall (fun _ hy ↦ he g hy)) ((diff_support _ _).trans hv),
    ← testPair_flip,← testPair_flip (diff [i] f)]
  simp only [testPair_shift i (smooth_of_support hU hf hs.2) (hl _ hg) hs.1,map_neg]

theorem dir_pair (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : TestIn U f ∨ TestIn U g) (i : Fin n) :
    testPair f (diff [i] g) = - testPair (diff [i] f) g := by
  rcases hs with h|h
  · exact shift_local hU hf hg h i
  · apply (starRingEnd ℂ).injective
    rw [testPair_flip,map_neg,testPair_flip,shift_local hU hg hf h i,neg_neg]

theorem adjoint (hU : IsOpen U) (h : P.Smooth U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hs : TestIn U f ∨ TestIn U g) : testPair f (P.act g) = testPair (P.adj.act f) g := by
  induction P generalizing f g with
  | coeff a => exact testPair_mul _ _ _
  | dir i =>
    rw [adj,act,act,act,testPair_scalar]
    simpa [act] using dir_pair hU hf hg hs i
  | lower _ _ ih => exact ih h hf hg hs
  | comp P Q ih il =>
    rw [adj,regrade_act,act,act,ih h.1 hf (smooth hU h.2 hg) (hs.imp id (·.act Q)),
      il h.2 (smooth hU (adj_smooth h.1) hf) hg (hs.imp (·.act P.adj) id)]
  | plus P Q ih il =>
    have h1 := ih h.1 hf hg hs
    have h2 := il h.2 hf hg hs
    simp only [adj,act,testPair,map_add,mul_add,add_mul]
    rw [integral_add (pair_integrable hU hf (smooth hU h.1 hg) (hs.imp id (·.act P)))
      (pair_integrable hU hf (smooth hU h.2 hg) (hs.imp id (·.act Q))),
      integral_add (pair_integrable hU (smooth hU (adj_smooth h.1) hf) hg (hs.imp (·.act P.adj) id))
      (pair_integrable hU (smooth hU (adj_smooth h.2) hf) hg (hs.imp (·.act Q.adj) id))]
    exact congrArg₂ (· + ·) h1 h2
  | total R ih =>
    simp only [adj,act,testPair,map_sum,Finset.mul_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ ↦ pair_integrable hU hf (smooth hU (h i) hg)
      (hs.imp id (·.act (R i)))),integral_finsetSum _ (fun i _ ↦ pair_integrable hU
      (smooth hU (adj_smooth (h i)) hf) hg (hs.imp (·.act (R i).adj) id))]
    exact Finset.sum_congr rfl fun i _ ↦ ih i (h i) hf hg hs

end Op

end ANNS.Hodge
