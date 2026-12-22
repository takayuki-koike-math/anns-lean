module

public import ANNS.ChapterIII.RegularCompactWeights

/-! # ANNS III.2.96. Restriction of compactly supported chart weights to closed subsets of a target chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}

/-- The source chart e and the target chart, read as the map g on S. -/
structure View (e : OpenPartialHomeomorph X (Model p)) (S : Set X) (g : X → H n) where
  openSet : IsOpen S
  representative : H p → H n
  agree : ∀ z, representative (Atlas.Paired.join p z) = g (e.symm z)
  analytic : ∀ z ∈ e.target, e.symm z ∈ S →
    AnalyticAt ℂ representative (Atlas.Paired.join p z)

namespace View

variable (Hc : View e S g)

def sheet : Sheet p S g where
  domain := e.target ∩ e.symm ⁻¹' S
  isOpen := e.continuousOn_symm.isOpen_inter_preimage e.open_target Hc.openSet
  param := e.symm
  maps _ hz := hz.2
  inj := e.symm.injOn.mono inter_subset_left
  frame z := fderiv ℂ Hc.representative (Atlas.Paired.join p z)
  smooth L z hz := by
    rw [show g ∘ e.symm = Hc.representative ∘ Atlas.Paired.join p from
      (funext Hc.agree).symm]
    exact (Source.base L).contDiff.contDiffAt.comp _
      ((((Hc.analytic z hz.1 hz.2).contDiffAt (n := 1)).restrict_scalars ℝ).comp _
        (Atlas.Paired.join p).contDiff.contDiffAt)
  det L z hz := by
    rw [show g ∘ e.symm = Hc.representative ∘ Atlas.Paired.join p from
      (funext Hc.agree).symm]
    exact Source.base_jac L (Hc.analytic z hz.1 hz.2).differentiableAt

theorem frame_cont : ContinuousOn Hc.sheet.frame Hc.sheet.domain := by
  intro z hz
  exact (((Hc.analytic z hz.1 hz.2).fderiv.continuousAt).comp
    (Atlas.Paired.join p).continuous.continuousAt).continuousWithinAt

theorem bounded_weight (hc : Continuous v) (hs : HasCompactSupport v)
    (hv : tsupport v ⊆ e.source) (hn : ∀ x, 0 ≤ v x) (hd : IsClosed D) (hi : D ⊆ S) :
    Hc.sheet.BoundedWeight (D.indicator v) := by
  have he (x) (hx : D.indicator v x ≠ 0) : x ∈ tsupport v ∩ D := by
    by_cases hy : x ∈ D
    · rw [indicator_of_mem hy] at hx
      exact ⟨subset_tsupport _ hx,hy⟩
    exact (hx (indicator_of_notMem hy _)).elim
  have hm : tsupport v ∩ D ⊆ e.source := inter_subset_left.trans hv
  have ht : e '' (tsupport v ∩ D) ⊆ Hc.sheet.domain := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨e.map_source (hm hx),by rw [mem_preimage,e.left_inv (hm hx)];exact hi hx.2⟩
  refine ⟨?_,?_,_,ht,(hs.isCompact.inter_right hd).image_of_continuousOn
    (e.continuousOn.mono hm),Hc.frame_cont.mono ht,?_,?_⟩
  · intro x _ hx
    exact ⟨e x,ht ⟨x,he x hx,rfl⟩,e.left_inv (hm (he x hx))⟩
  · exact fun _ _ => Set.indicator_nonneg (fun z _ => hn z) _
  · apply (hc.comp_continuousOn (e.continuousOn_symm.mono (ht.trans
      (show Hc.sheet.domain ⊆ e.target from inter_subset_left)))).congr
    rintro _ ⟨x,hx,rfl⟩
    change D.indicator v (e.symm (e x)) = v (e.symm (e x))
    rw [e.left_inv (hm hx),indicator_of_mem hx.2]
  intro z hz hvz
  exact ⟨e.symm z,he _ hvz,e.right_inv hz.1⟩

end View

end ANNS.ChapterIII.RegularIntegration

