module

public import ANNS.ChapterI.GreeneManifoldTests

/-! # An additive assertion about smooth tests can be proved locally
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}


variable [SigmaCompactSpace M] [T2Space M]

theorem Test.split (hf : Test n U f) {V W : Set M} (hv : IsOpen V)
    (hw : IsOpen W) (hs : tsupport f ⊆ V ∪ W) :
    ∃ g h,Test n U g ∧ Test n U h ∧ tsupport g ⊆ V ∧ tsupport h ⊆ W ∧ f = g+h := by
  obtain ⟨a,ha,he,_⟩ := cutoff n (hf.compact.diff hw) hv
    (fun _ hp ↦ (hs hp.1).resolve_right hp.2)
  let b := fun p ↦ 1-a p
  have hb : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ b := contMDiff_const.sub ha.smooth
  refine ⟨a*f,b*f,hf.mul_left ha.smooth,hf.mul_left hb,
    tsupport_mul_subset_left.trans ha.support,?_,?_⟩
  · intro p hp
    by_contra hn
    have h : p ∈ tsupport f := tsupport_mul_subset_right hp
    have hz : b*f =ᶠ[𝓝 p] 0 := by
      filter_upwards [he p ⟨h,hn⟩] with q hq
      simp [b,hq]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp
  · funext p
    simp only [Pi.add_apply,Pi.mul_apply,b]
    ring

theorem localize (Q : (M → ℝ) → Prop) (hz : Q 0)
    (ha : ∀ g h,Test n U g → Test n U h → Q g → Q h → Q (g+h))
    (hl : ∀ p ∈ U,∃ V : Set M,IsOpen V ∧ p ∈ V ∧ ∀ g,Test n U g → tsupport g ⊆ V → Q g)
    (hf : Test n U f) : Q f := by
  let P : Set M → Prop := fun s ↦ ∃ V : Set M,IsOpen V ∧ s ⊆ V ∧
    ∀ g,Test n U g → tsupport g ⊆ V → Q g
  have H : P (tsupport f) := by
    refine IsCompact.induction_on (p := P) hf.compact ?_ ?_ ?_ ?_
    · refine ⟨∅,isOpen_empty,Subset.rfl,fun g _ hg ↦ ?_⟩
      rw [show g = 0 from funext fun _ ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hg h)]
      exact hz
    · rintro s t hs ⟨V,hv,ht,H⟩
      exact ⟨V,hv,hs.trans ht,H⟩
    · rintro s t ⟨V,hv,hs,H⟩ ⟨W,hw,ht,H'⟩
      refine ⟨V ∪ W,hv.union hw,union_subset_union hs ht,fun w hw' hs' ↦ ?_⟩
      obtain ⟨g,h,hg,hh,hg',hh',rfl⟩ := hw'.split hv hw hs'
      exact ha _ _ hg hh (H _ hg hg') (H' _ hh hh')
    · intro p hp
      obtain ⟨V,hv,hp',H⟩ := hl p (hf.support hp)
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hp'),V,hv,Subset.rfl,H⟩
  obtain ⟨_,_,hs,h⟩ := H
  exact h f hf hs


end Beltrami

end ANNS.GreeneWu
