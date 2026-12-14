module

public import ANNS.ChapterI.EllipticDistributionParts

/-! # The weak action on smooth data is the original classical system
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

open TopologicalSpace
variable {Ω : Opens (Chart n)} {U K : Set (Chart n)}
    {T : Fin r → LocalDistribution Ω} {g : Fin r → Chart n → ℂ}


theorem density_transpose_system (hU : IsOpen U) (hA : SmoothCoefficients U A)
    {v ψ : Fin r → Chart n → ℂ} (hv : ∀ a,ContDiffOn ℝ ∞ (v a) U)
    (hf : ∀ b,ContDiff ℝ ∞ (ψ b)) (hc : ∀ b,HasCompactSupport (ψ b))
    (hs : ∀ b,tsupport (ψ b) ⊆ U) :
    ∑ a,densityPair (v a) (transposeSystem A ψ a) =
      ∑ b,densityPair (runSystem A v b) (ψ b) := by
  let J := Fin r × JetIndex n m
  let R := fun a (p : J) ↦ transposeTerm (canonicalWord p.2.2)
    (fun y ↦ A p.2 y p.1 a) (ψ p.1)
  let L := fun b (p : J) y ↦ A p.2 y b p.1 * diff (canonicalWord p.2.2) (v p.1) y
  have h1 (a) : densityPair (v a) (transposeSystem A ψ a) =
      ∑ b,∑ z,densityPair (v a) (R a (b,z)) := by
    have hi (p : J) : Integrable (fun y ↦ v a y * R a p y) volume := by
      obtain ⟨hh,ht⟩ := transpose_term_test hU (hA p.2 p.1 a) (hf p.1) (hc p.1)
        (hs p.1) (canonicalWord p.2.2)
      exact density_integrable hU (hv a) hh
        ((hc p.1).of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans (hs p.1))
    have he := integral_finsetSum Finset.univ (fun p _ ↦ hi p)
    simp only [J,Fintype.sum_prod_type] at he
    unfold densityPair transposeSystem transposeEntry
    simp only [Finset.mul_sum]
    exact he
  have h2 (b) : densityPair (runSystem A v b) (ψ b) =
      ∑ a,∑ z,densityPair (L b (a,z)) (ψ b) := by
    have hi (p : J) : Integrable (fun y ↦ L b p y * ψ b y) volume :=
      density_integrable hU ((hA p.2 b p.1).mul (diff_smooth hU (hv p.1) _))
        (hf b) (hc b) (hs b)
    have he := integral_finsetSum Finset.univ (fun p _ ↦ hi p)
    simp only [J,Fintype.sum_prod_type] at he
    simp only [densityPair,run_entries,systemEntry,Finset.sum_mul]
    exact he
  rw [Finset.sum_congr rfl (fun a _ ↦ h1 a),Finset.sum_congr rfl (fun b _ ↦ h2 b),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl fun z _ ↦
    density_transpose hU (hA z b a) (hv a) (hf b) (hc b) (hs b) (canonicalWord z.2)

theorem classical_distribution_iff (hU : IsOpen U) (hA : SmoothCoefficients U A)
    {v : Fin r → Chart n → ℂ} (hv : ∀ a,ContDiffOn ℝ ∞ (v a) U) (hr : IsRepresentative T v U)
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U) :
    DistributionEquation U A T g ↔ ∀ b,EqOn (runSystem A v b) (g b) U := by
  have he (L) (hl : L ⊆ U) (hL : IsCompact L) (ψ : Fin r → Chart n → ℂ)
      (hf : ∀ b,ContDiff ℝ ∞ (ψ b)) (hs : ∀ b,tsupport (ψ b) ⊆ L) :
      ∑ a,distributionValue (T a) (transposeSystem A ψ a) =
        ∑ b,densityPair (runSystem A v b) (ψ b) := by
    rw [← density_transpose_system hU hA hv hf
      (fun b ↦ hL.of_isClosed_subset (isClosed_tsupport _) (hs b)) (fun b ↦ (hs b).trans hl)]
    exact Finset.sum_congr rfl fun a _ ↦ hr a _ (smooth_transpose_test hU hA hl hL hf hs a)
      (hL.of_isClosed_subset (isClosed_tsupport _) (transpose_support A hL.isClosed hs a))
      ((transpose_support A hL.isClosed hs a).trans hl)
  constructor
  · intro h b
    have hb : ContDiffOn ℝ ∞ (runSystem A v b) U :=
      ContDiffOn.sum fun z _ ↦ ContDiffOn.sum fun a _ ↦
        (hA z b a).mul (diff_smooth hU (hv a) (canonicalWord z.2))
    apply density_unique hU hb (hg b)
    intro f hf hc hs
    let ψ := fun a ↦ if a = b then f else (0 : Chart n → ℂ)
    have hψ (a) : ContDiff ℝ ∞ (ψ a) := by unfold ψ; split <;> [exact hf; exact contDiff_const]
    have hsψ (a) : tsupport (ψ a) ⊆ tsupport f := by unfold ψ; split <;> simp
    have he' := (he _ hs hc ψ hψ hsψ).symm.trans (h _ hs hc ψ hψ hsψ)
    have ht (u : Fin r → Chart n → ℂ) : ∑ a,densityPair (u a) (ψ a) = densityPair (u b) f := by
      rw [Finset.sum_eq_single b]
      · simp [ψ]
      · intro a _ ha
        simp [ψ,ha,densityPair]
      · simp
    rwa [ht,ht] at he'
  · intro h L hl hL ψ hf hs
    rw [he _ hl hL ψ hf hs]
    exact Finset.sum_congr rfl fun b _ ↦ density_local (h b) ((hs b).trans hl)

end ANNS.EllipticLocal
