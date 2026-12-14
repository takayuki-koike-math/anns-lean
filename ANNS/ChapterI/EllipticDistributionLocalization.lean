module

public import ANNS.ChapterI.EllipticDistributionUniqueness

/-! # Locality of the LF distribution pairing

Split a smooth test across two opens. Compact induction then gives descent without any finiteness assumption on the entire atlas.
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


variable {V : Set (Chart n)}

theorem IsRepresentative.union (hU : IsOpen U) (hV : IsOpen V) (hu : U ⊆ Ω) (hv : V ⊆ Ω)
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) (U ∪ V))
    (h : IsRepresentative T g U) (h' : IsRepresentative T g V) :
    IsRepresentative T g (U ∪ V) := by
  intro a f hf hs ht
  have hout : tsupport f \ V ⊆ U := fun _ hy ↦ (ht hy.1).resolve_right hy.2
  obtain ⟨c,hc,_,hcu,hone⟩ := cutoff_window hU hout (hs.diff hV)
  let p := fun y ↦ c y * f y
  let q := fun y ↦ (1-c y) * f y
  have hp : ContDiff ℝ ∞ p := hc.mul hf
  have hq : ContDiff ℝ ∞ q := (contDiff_const.sub hc).mul hf
  have hp' : HasCompactSupport p := hs.mul_left
  have hq' : HasCompactSupport q := hs.mul_left
  have hpU : tsupport p ⊆ U := tsupport_mul_subset_left.trans hcu
  have hqV : tsupport q ⊆ V := by
    intro y hy
    by_contra hn
    have hw := hone (show y ∈ tsupport f \ V from ⟨tsupport_mul_subset_right hy,hn⟩)
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hy
    filter_upwards [mem_interior_iff_mem_nhds.mp hw] with z hz
    change (1-c z)*f z = 0
    rw [show c z = 1 from hz,sub_self,zero_mul]
  let P : TestFunctions.Space Ω := ⟨p,hp,hp',hpU.trans hu⟩
  let Q : TestFunctions.Space Ω := ⟨q,hq,hq',hqV.trans hv⟩
  have he : f = fun y ↦ p y + q y := by funext y; unfold p q; ring
  have he' : f = (⇑(P + Q)) := he
  have h1 : T a P = densityPair (g a) p :=
    (distributionValue_test _ P).symm.trans (h a p hp hp' hpU)
  have h2 : T a Q = densityPair (g a) q :=
    (distributionValue_test _ Q).symm.trans (h' a q hq hq' hqV)
  conv_lhs => rw [he',distributionValue_test,map_add,h1,h2]
  conv_rhs => rw [he]
  unfold densityPair
  simp only [mul_add]
  exact (integral_add (density_integrable hU ((hg a).mono subset_union_left) hp hp' hpU)
    (density_integrable hV ((hg a).mono subset_union_right) hq hq' hqV)).symm

theorem represents_of_local (hu : U ⊆ Ω)
    (hg : ∀ a,ContDiffOn ℝ ∞ (g a) U)
    (h : ∀ y ∈ U,∃ V : Set (Chart n),IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ IsRepresentative T g V) :
    IsRepresentative T g U := by
  intro a f hf hs ht
  let P := fun L : Set (Chart n) ↦ ∃ V : Set (Chart n),IsOpen V ∧ L ⊆ V ∧ V ⊆ U ∧
    IsRepresentative T g V
  have hz : IsRepresentative T g ∅ := by
    intro b φ _ _ hφ
    have h0 : φ = (↑(0 : TestFunctions.Space Ω) : Chart n → ℂ) :=
      funext fun y ↦ image_eq_zero_of_notMem_tsupport (fun hy ↦ hφ hy)
    rw [h0,distributionValue_test,map_zero]
    change 0 = ∫ y,g b y * 0
    simp
  have hP : P (tsupport f) := by
    apply IsCompact.induction_on hs (p := P)
    · exact ⟨∅,isOpen_empty,Subset.rfl,empty_subset _,hz⟩
    · rintro _ _ hh ⟨V,ho,hV,hv,he⟩
      exact ⟨V,ho,hh.trans hV,hv,he⟩
    · rintro _ _ ⟨V,ho,hV,hv,he⟩ ⟨W,hw,hW,hw',he'⟩
      have hi := union_subset hv hw'
      exact ⟨V ∪ W,ho.union hw,union_subset_union hV hW,hi,
        IsRepresentative.union ho hw (hv.trans hu) (hw'.trans hu)
          (fun i ↦ (hg i).mono hi) he he'⟩
    · intro y hy
      obtain ⟨V,ho,hV,hv,he⟩ := h y (ht hy)
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hV),V,ho,Subset.rfl,hv,he⟩
  obtain ⟨V,_,hV,_,he⟩ := hP
  exact he a f hf hs hV

end ANNS.EllipticLocal
