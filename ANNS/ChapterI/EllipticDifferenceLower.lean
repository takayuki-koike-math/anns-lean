module

public import ANNS.ChapterI.EllipticDifferenceL2

/-! # Local differences lose at most one derivative

Insert a compact cutoff around the segment before using the global translation estimate.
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

theorem cutoff_window (hU : IsOpen U) (hs : K ⊆ U) (hK : IsCompact K) :
    ∃ c : Chart n → ℂ,ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ tsupport c ⊆ U ∧
      K ⊆ interior {x | c x = 1} := by
  obtain ⟨a,hc,ha,he⟩ := CompactSchwartzCutoffs.exists_cutoff hK hU hs
  exact ⟨a,a.smooth ⊤,hc,ha,subset_interior_iff_mem_nhdsSet.mpr he⟩

def multiplyCut {c f : Chart n → ℂ} (hc : ContDiff ℝ ∞ c) (hs : HasCompactSupport c)
    (hf : ContDiff ℝ ∞ f) : Cut n :=
  ⟨SmoothFields.ofContDiff _ _ _ (hc.mul hf),hs.mul_right⟩

theorem LocallyNull.delta (hU : IsOpen U) (i : Fin n) (hs : ∀ t,ContDiff ℝ ∞ (F t))
    (hf : LocallyNull U F) (hd : LocallyNull U (fun t ↦ diff [i] (F t))) :
    LocallyNull U (EllipticLocal.delta i F) := by
  intro K hK hk
  obtain ⟨L,hL,hl,hkl,hm⟩ := moving_inside hU hK hk i
  obtain ⟨c,hc,hcs,hcu,hce⟩ := cutoff_window hU hl hL
  let g := fun t ↦ multiplyCut hc hcs (hs t)
  let G : ℕ → Chart n → ℂ := fun t ↦ (g t).val.val
  have hv : Vanishes univ (fun t ↦ diff [i] (G t)) := by
    apply Vanishes.extend (K := tsupport c)
    · have h₁ := (hf _ hcu hcs).mul hcs (diff_smooth_global [i] hc).continuous.continuousOn
      have h₂ := (hd _ hcu hcs).mul hcs hc.continuous.continuousOn
      exact (h₁.add h₂).congr fun t x _ ↦
        (derivative_mul isOpen_univ hc.contDiffOn (hs t).contDiffOn i x (mem_univ x)).symm
    · exact Eventually.of_forall fun t x hx ↦ image_eq_zero_of_notMem_tsupport
        (fun h ↦ hx (tsupport_mul_subset_left (f := c) (g := F t) (diff_support [i] (G t) h)))
  have hw := hv.norm_zero (u := fun t ↦ jet (zeroIndex n) (wordCut [i] (g t)))
    fun t ↦ jet_value _
  have hz : Vanishes K (EllipticLocal.delta i G) :=
    Vanishes.of_ae (fun t ↦ differenceLp i t (jet (zeroIndex n) (g t)))
      (squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ differenceLp_le i t (g t)) hw)
      fun t ↦ differenceLp_ae _ _ (jet_value _)
  have he (t : ℕ) (x : Chart n) (hx : x ∈ L) : G t x = F t x := by
    change c x * F t x = _
    rw [show c x = 1 from interior_subset (hce hx),one_mul]
  apply hz.congr_eventually
  filter_upwards [hm] with t ht x hx
  rw [EllipticLocal.delta,EllipticLocal.delta,EllipticLocal.moves,EllipticLocal.moves,he t _ (ht x hx),he t _ (hkl hx)]

def LocalJets (U : Set (Chart n)) (m : ℕ) (F : ℕ → Chart n → ℂ) :=
  ∀ K ⊆ U, IsCompact K → NullJets U K m F

theorem LocalJets.difference {m l : ℕ} (hU : IsOpen U) (i : Fin n)
    (hs : ∀ t,ContDiff ℝ ∞ (F t)) (hf : LocalJets U m F) (hl : l < m) :
    LocalJets U l (delta i F) := by
  intro K hk hK
  refine ⟨fun t ↦ (quotients_smooth hs [i] t).contDiffOn,?_⟩
  intro z hz
  change Vanishes _ (fun t ↦ diff z (quotients [i] F t))
  rw [diff_quotients _ _ hs]
  exact LocallyNull.delta (F := fun t ↦ diff z (F t)) hU i
    (fun t ↦ diff_smooth_global _ (hs t))
    (fun L hL hl' ↦ (hf L hL hl').small z (by omega))
    (fun L hL hl' ↦ (hf L hL hl').small (i::z) (by simp only [List.length_cons]; omega)) K hk hK

end ANNS.EllipticLocal
