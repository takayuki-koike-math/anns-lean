module

public import ANNS.ChapterI.EllipticMovingCarriers

/-! # Local vanishing under small translations and bounded multipliers

The estimates are eventual in the sequence parameter. All movements are
performed inside a fixed compact subset of the open chart.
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

def LocallyNull (U : Set (Chart n)) (F : ℕ → Chart n → ℂ) : Prop :=
  ∀ K ⊆ U, IsCompact K → Vanishes K F

theorem Vanishes.congr_eventually (hf : Vanishes K F) (he : ∀ᶠ t in atTop, EqOn (F t) (G t) K) :
    Vanishes K G := by
  obtain ⟨u,hu,ha⟩ := hf
  refine ⟨u,hu,?_⟩
  filter_upwards [he,ha] with t ht h
  exact h.mono fun _ hx hk ↦ (congrArg norm (ht hk)).ge.trans (hx hk)

theorem Vanishes.mul_family (hf : Vanishes K F)
    {D : ℝ} (hD : ∀ᶠ t in atTop,∀ x ∈ K, ‖G t x‖ ≤ D) :
    Vanishes K (fun t x ↦ G t x * F t x) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨fun t ↦ D • g t,?_,?_⟩
  · simp only [norm_smul]
    simpa using hg.const_mul ‖D‖
  · filter_upwards [he,hD] with t ht hb
    filter_upwards [ht,Lp.coeFn_smul D (g t)] with x hx hz h
    rw [hz,Pi.smul_apply,norm_smul,norm_mul]
    exact mul_le_mul ((hb x h).trans (le_abs_self _)) (hx h) (norm_nonneg _) (norm_nonneg _)

theorem Vanishes.moves (hf : Vanishes L F) (i : Fin n)
    (hm : ∀ᶠ t in atTop, ∀ x ∈ K, stepVector i t + x ∈ L) :
    Vanishes K (EllipticLocal.moves i F) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨fun t ↦ shift volume (-stepVector i t) (g t),?_,?_⟩
  · simpa only [shift_norm] using hg
  · filter_upwards [he,hm] with t ht hb
    have h := (measurePreserving_add_left volume (stepVector i t)).quasiMeasurePreserving
    filter_upwards [h.tendsto_ae.eventually ht,shift_ae volume (-stepVector i t) (g t)] with x hx hz hK
    rw [hz,neg_neg]
    exact hx (hb x hK)

theorem LocallyNull.moves (hf : LocallyNull U F) (hU : IsOpen U) (i : Fin n) :
    LocallyNull U (EllipticLocal.moves i F) := by
  intro K hs hK
  obtain ⟨L,hL,hl,_,hm⟩ := moving_inside hU hs hK i
  exact (hf L hl hL).moves i hm

theorem LocallyNull.add (hf : LocallyNull U F) (hg : LocallyNull U G) :
    LocallyNull U (fun t y ↦ F t y + G t y) := fun K hs hK ↦ (hf K hs hK).add (hg K hs hK)

theorem LocallyNull.sub (hf : LocallyNull U F) (hg : LocallyNull U G) :
    LocallyNull U (fun t y ↦ F t y - G t y) := fun K hs hK ↦ (hf K hs hK).sub (hg K hs hK)

theorem LocallyNull.congr (hf : LocallyNull U F) (he : ∀ t,EqOn (F t) (G t) U) :
    LocallyNull U G := fun K hs hK ↦ (hf K hs hK).congr fun t ↦ (he t).mono hs

theorem LocallyNull.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Chart n → ℂ}
    (h : ∀ i, LocallyNull U (f i)) :
    LocallyNull U (fun t y ↦ ∑ i ∈ s,f i t y) :=
  fun K hs hK ↦ Vanishes.sum s (fun i ↦ h i K hs hK)

end ANNS.EllipticLocal
