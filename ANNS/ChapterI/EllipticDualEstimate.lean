module

public import ANNS.ChapterI.EllipticDualPerturbation
public import ANNS.ChapterI.EllipticTestFamilies

/-! # Absorption estimate for the weak equation

Compact carriers with small leading coefficient oscillation allow a quarter of the L² norm to be absorbed. Testing of order one removes the low frequency remainder.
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

def DualControlled (A : Coefficients n r m) (K : Set (Chart n)) : Prop :=
  ∀ v : ℕ → Fin r → Cut n, (∀ t a,tsupport (raw (v t) a) ⊆ K) →
    (∀ a ψ,TestFamily 1 ψ → Tendsto (fun t ↦ testPair (raw (v t) a) (ψ t)) atTop (𝓝 0)) →
    (∀ ψ : Fin r → ℕ → Chart n → ℂ,(∀ b,TestFamily m (ψ b)) →
      Tendsto (fun t ↦ testTop A (raw (v t)) (fun b ↦ ψ b t)) atTop (𝓝 0)) →
    ∀ a,Vanishes univ (fun t ↦ raw (v t) a)

theorem dual_absorption (hm : 0 < m) (h : EllipticAt A x)
    (hA : ∀ a z,Continuous (fun y ↦ entry A y a z)) :
    ∃ δ : ℝ,0 < δ ∧ ∀ K : Set (Chart n), Oscillation A x K δ → DualControlled A K := by
  obtain ⟨C,hC⟩ := highJet_bound h hm
  let D := ∑ _z : TopIndex n r m,C m
  let δ := (4*|D|+1)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ * D ≤ 1/4 := by
    unfold δ
    rw [inv_mul_le_iff₀ (by positivity : 0 < 4*|D|+1)]
    linarith [le_abs_self D]
  refine ⟨δ,hδ,?_⟩
  intro K ho v hv hlo hhi
  choose g hg hb using fun t ↦ norming_split h (values (v t))
  let high := fun t ↦ highData h (g t)
  let low := fun t a ↦ lowData (g t a)
  let T := fun t ↦ testTop A (raw (v t)) (fun b ↦ physical (high t b))
  let L := fun t ↦ ∑ a,testPair (raw (v t) a) (physical (low t a))
  have ht : Tendsto T atTop (𝓝 0) := by
    apply hhi (fun b t ↦ physical (high t b))
    intro b
    exact physical_family (g := fun t ↦ high t b)
      fun w hw ↦ ⟨C w.length,fun t ↦ hC _ (hg t) w hw b⟩
  have hl : Tendsto L atTop (𝓝 0) := by
    have h₁ (a : Fin r) : TestFamily 1 (fun t ↦ physical (low t a)) :=
      physical_family (g := fun t ↦ low t a) fun w _ ↦
        ⟨_,fun t ↦ lowJet_bound _ (hg t a) w⟩
    simpa only [L,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ ↦ hlo a _ (h₁ a))
  have hbound (t : ℕ) :
      vectorNorm (values (v t)) ≤ 2 * (‖T t‖ + ‖L t‖) := by
    have he := pairing_perturb hδ.le ho hA (v t) (hv t) (high t) (D := C m) (by
      intro z
      have hp := hC (g t) (hg t) (canonicalWord z.1) (by rw [canonicalWord_length]) z.2
      rwa [canonicalWord_length] at hp)
    have hn : 0 ≤ vectorNorm (values (v t)) := by unfold vectorNorm; positivity
    have hh := hb t
    rw [pairing_low] at hh
    have hh' := norm_le_norm_sub_add (pairing (values (v t)) (principalTest A x (high t))) (T t)
    change ‖_ - T t‖ ≤ vectorNorm (values (v t)) * (δ * D) at he
    simp only [T,L,low,high] at hh' he ⊢
    linarith only [hh,he,hh',mul_le_mul_of_nonneg_left hd hn]
  intro a
  apply Vanishes.of_ae (fun t ↦ values (v t) a) _ (fun t ↦ values_ae _ _)
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ le_trans
    (Finset.single_le_sum (f := fun b ↦ ‖values (v t) b‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ a)) (hbound t))
  simpa using (ht.norm.add hl.norm).const_mul 2

theorem dual_neighborhood (hm : 0 < m) (h : EllipticAt A x)
    (hc : ∀ a z,Continuous (fun y ↦ entry A y a z)) :
    ∃ W : Set (Chart n),IsOpen W ∧ x ∈ W ∧ ∀ K ⊆ W,DualControlled A K := by
  obtain ⟨δ,hδ,hb⟩ := dual_absorption hm h hc
  have he : ∀ᶠ y in 𝓝 x, ∀ a z, ‖entry A x a z - entry A y a z‖ ≤ δ := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro z
    have ht : ContinuousAt (fun y ↦ ‖entry A x a z - entry A y a z‖) x :=
      (continuousAt_const.sub (hc a z).continuousAt).norm
    exact (ht.eventually (gt_mem_nhds (by simpa using hδ : ‖entry A x a z -
      entry A x a z‖ < δ))).mono fun _ hy ↦ hy.le
  obtain ⟨W,hW,hw,hx⟩ := mem_nhds_iff.mp he
  exact ⟨W,hw,hx,fun K hK ↦ hb _ fun y hy ↦ hW (hK hy)⟩

end ANNS.EllipticLocal
