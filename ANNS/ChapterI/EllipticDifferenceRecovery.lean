module

public import ANNS.ChapterI.EllipticDifferenceLower

/-! # Recovering the top order after localization

Apply the principal estimate to a cutoff equal to one near the desired compact set.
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

variable {n r m : ℕ} {U : Set (Chart n)} {A : Coefficients n r m}
    {F : Fin r → ℕ → Chart n → ℂ}

def operatorFamily (A : Coefficients n r m) (F : Fin r → ℕ → Chart n → ℂ)
    (a : Fin r) (t : ℕ) (x : Chart n) := applyOperator A (fun y b ↦ F b t y) x a

theorem operatorFamily_smooth (hA : ∀ z a b,ContDiff ℝ ∞ (fun x ↦ A z x a b))
    (hF : ∀ b t,ContDiff ℝ ∞ (F b t)) (a : Fin r) (t : ℕ) :
    ContDiff ℝ ∞ (operatorFamily A F a t) :=
  ContDiff.sum (fun z _ ↦ ContDiff.sum (fun b _ ↦
    (hA z a b).mul (diff_smooth_global (canonicalWord z.2) (hF b t))))

def WindowEstimate (A : Coefficients n r m) (U : Set (Chart n)) : Prop :=
  ∀ L ⊆ U,IsCompact L → ∃ D, TopControlled A L D

theorem recover_local_jets (hU : IsOpen U)
    (hA : ∀ z a b,ContDiff ℝ ∞ (fun x ↦ A z x a b))
    (hw : WindowEstimate A U) (hF : ∀ b t, ContDiff ℝ ∞ (F b t))
    (hf : ∀ b,LocalJets U (m-1) (F b))
    (ho : ∀ a,LocallyNull U (operatorFamily A F a)) (b : Fin r) :
    LocalJets U m (F b) := by
  intro K hs hK
  refine ⟨fun t ↦ (hF b t).contDiffOn,?_⟩
  intro w hle
  rcases hle.eq_or_lt with he|hlt
  · obtain ⟨α,hα⟩ := index_of_word w he
    obtain ⟨c,hc,hcs,hcu,hce⟩ := cutoff_window hU hs hK
    let u := fun t a ↦ multiplyCut hc hcs (hF a t)
    obtain ⟨D,hD⟩ := hw _ hcu hcs
    have hout (a : Fin r) : NullJets U (tsupport c) 0
        (fun t y ↦ c y * operatorFamily A F a t y) :=
      NullJets.of_zero (fun t ↦ (hc.mul (operatorFamily_smooth hA hF a t)).contDiffOn)
        ((ho a _ hcu hcs).mul hcs hc.continuous.continuousOn)
    have ht := local_top_tendsto hU hcu hcs (fun z a d ↦ (hA z a d).contDiffOn)
      hc.contDiffOn (fun a ↦ hf a _ hcu hcs) hout hD u
      (fun t a ↦ tsupport_mul_subset_left (f := c) (g := F a t))
      (fun t a _ _ ↦ rfl) (by omega) (by omega) α b
    have hv := Vanishes.of_ae (K := K) _ ht fun t ↦ jet_ae α (u t b)
    apply hv.congr
    intro t x hx
    refine (diff_index isOpen_univ (smooth _ _ (u t b).val).contDiffOn hα (mem_univ x)).symm.trans ?_
    apply diff_congr isOpen_interior _ w (hce hx)
    intro y hy
    change c y * F b t y = _
    rw [show c y = 1 from interior_subset hy,one_mul]
  · exact (hf b _ hs hK).small w (by omega)

end ANNS.EllipticLocal
