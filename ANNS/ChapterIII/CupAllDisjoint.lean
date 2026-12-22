module

public import ANNS.ChapterIII.CupTwoCenters
public import ANNS.ChapterIII.CupPairCollision
public import ANNS.ChapterIII.CupCenterDisplacement
public import ANNS.ChapterIII.CupActiveLimit
public import ANNS.ChapterIII.CupUltraTest

/-! # Separation of the interiors of active simplices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E) {δ : ℝ}

/-- A sequence of interior intersections of distinct active simplices
cannot persist at arbitrarily small scales. -/
theorem interiors_separate [CompactSpace M]
    {ι : Type} {l : Ultrafilter ι} {t : ι → ℝ}
    (ht0 : Tendsto t (l : Filter ι) (𝓝 0)) (hδ : 0 < δ)
    (B : ∀ i, Sample (range R.emb) (2*n) δ (t i))
    {v w : ι → Fin (2*n+1) → E}
    (hv : ∀ i, R.ActiveTuple (B i) (v i)) (hw : ∀ i, R.ActiveTuple (B i) (w i))
    (hne : ∀ i, range (v i) ≠ range (w i))
    {α β : ι → ModelSpace (2*n)}
    (hα : ∀ i, α i ∈ interior (simplex (2*n))) (hβ : ∀ i, β i ∈ interior (simplex (2*n)))
    (he : ∀ i, R.param ((B i).f ∘ v i) (α i) = R.param ((B i).f ∘ w i) (β i)) :
    False := by
  choose a ha hva using fun i => (hv i).2
  choose a' ha' hwa using fun i => (hw i).2
  obtain ⟨x,u,hx,hu,hfix⟩ := R.active_scaled_limit (v := v) ht0 B ha hva
  obtain ⟨y,z,hy,hz,hfix'⟩ := R.active_scaled_limit (v := w) ht0 B ha' hwa
  have hx' : R.emb x ∈ range R.emb := ⟨x,rfl⟩
  have hy' : R.emb y ∈ range R.emb := ⟨y,rfl⟩
  have ht := fun i => (B i).pos
  have h₁ := fun i => interior_subset (hα i)
  have h₂ := fun i => interior_subset (hβ i)
  let V := fun i => (B i).f ∘ v i
  let W := fun i => (B i).f ∘ w i
  obtain ⟨hxy,e,he',hfixe⟩ := R.center_displacement (v := V) (w := W)
    ht ht0 hx hy hx' hy' ha ha' hu hz h₁ h₂ he
  rw [← hxy] at hfix'
  have hfixz (k) : fderiv ℝ R.proj (R.emb x) (z k + e) = z k + e := by
    rw [map_add,hfix',hfixe]
  have hz' := Sample.shifted B (w := w) hz he'
  have ht' : ∀ᶠ i in (l : Filter ι), 0 < t i := Eventually.of_forall ht
  have hG := (R.contDiffAt_proj hx').hasStrictFDerivAt_fderiv (by simp)
  have hV := tendsto_blend (scaled_vertices_tendsto (v := V) ht' ht0 hx hu) h₁
  have hW := tendsto_blend (scaled_vertices_tendsto (v := W) ht' ht0 hx hz') h₂
  obtain ⟨c,d,hn,hc,hd,hpos,hshare,hnew⟩ :=
    Scaled.pair_collision (v := V) (w := W) (α := α) (β := β) (m := fun i j k => v i j = w i k)
      ht' hu hz' hG hfix hfixz hV hW
      (Eventually.of_forall fun i => congrArg R.emb (he i))
      (Eventually.of_forall hα) (Eventually.of_forall hβ)
      (fun i _ _ h => congrArg (B i).f h)
      (fun i => new_label (hv i).1 (hw i).1 (hne i))
  obtain ⟨hc0,hd0⟩ := Sample.zero_for_pair B (v := v) (w := w) (a := a) (b := a')
    ht0 hδ (Eventually.of_forall fun i => ⟨(hv i).1,hva i⟩)
    (Eventually.of_forall fun i => ⟨(hw i).1,hwa i⟩) hu hz he' _
    (R.finrank_range_fderiv_proj hx').le hfix hfixz hc hd hpos hshare hnew
  exact hn.elim (fun h => h hc0) (fun h => h hd0)

theorem all_disjoint [CompactSpace M] (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ B : Sample (range R.emb) (2*n) δ t, R.AllDisjoint B := by
  apply eventually_of_ultra
  intro l t ht0 B bad
  have h (i) : ∃ v w, R.ActiveTuple (B i) v ∧ R.ActiveTuple (B i) w ∧
      range v ≠ range w ∧ ∃ α β, α ∈ interior (simplex (2*n)) ∧ β ∈ interior (simplex (2*n)) ∧
        R.param ((B i).f ∘ v) α = R.param ((B i).f ∘ w) β := by
    by_contra h
    apply bad i
    intro v w hv hw hne
    by_contra hf
    obtain ⟨_,⟨x,hx,rfl⟩,y,hy,he⟩ := Set.not_disjoint_iff.mp hf
    exact h ⟨v,w,hv,hw,hne,x,y,hx,hy,he.symm⟩
  choose v w hv hw hne α β hα hβ he using h
  exact R.interiors_separate ht0 hδ B hv hw hne hα hβ he

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
