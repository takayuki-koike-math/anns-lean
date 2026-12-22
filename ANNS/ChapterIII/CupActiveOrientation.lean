module

public import ANNS.ChapterIII.CupActiveLimit
public import ANNS.ChapterIII.CupSampleLimit

/-! # Eventual orientation of active tuples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology ContDiff

namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ} {b : A.Pure n}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : SmoothRetract b E)
  {ι : Type} {l : Ultrafilter ι} {t : ι → ℝ} {δ : ℝ} {a : ι → E}
  {v : ι → Fin (2*n+1) → E}

theorem active_eventually_signed [CompactSpace M]
    (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (B : ∀ i, Sample (range R.emb) (2*n) δ (t i))
    (ha : ∀ i, a i ∈ range R.emb) (hv : ∀ i j, (B i).Active (a i) (v i j))
    (hδ : 0 < δ) (hi : ∀ i, Injective (v i)) :
    ∀ᶠ i in (l : Filter ι), ∃ o : ℤ, (o = 1 ∨ o = -1) ∧
      TopParameters.Signed A (R.param ((B i).f ∘ v i)) o := by
  obtain ⟨x,u,hx,hu,hfix⟩ := R.active_scaled_limit ht0 B ha hv
  obtain ⟨hn,hl⟩ := Sample.active_limit B (v:=v) (x:=a) ht0 hδ
    (Eventually.of_forall fun i => ⟨hi i,hv i⟩) hu
  have hedges := NetPacking.linearIndependent_sphere_differences hn hl
  exact R.eventually_signed_param (v:=fun i => (B i).f ∘ v i)
    (Eventually.of_forall fun i => (B i).pos) ht0 hx hu hedges hfix

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
