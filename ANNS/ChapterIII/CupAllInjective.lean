module

public import ANNS.ChapterIII.CupUltraTest
public import ANNS.ChapterIII.CupSingleCollision
public import ANNS.ChapterIII.CupCenterDisplacement
public import ANNS.ChapterIII.CupActiveOrientation

/-! # Uniform injectivity of the retracted active simplices -/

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

open ANNS.SimplexCurrents
namespace ANNS.ChapterIII.IntersectionCup.SmoothRetract
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ} {b : A.Pure n}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : SmoothRetract b E)
  {ι : Type} {l : Ultrafilter ι} {t : ι → ℝ} {δ : ℝ} {a : ι → E}
  {v : ι → Fin (2*n+1) → E}

/-- A sequence of distinct parameter pairs with the same image would
induce a nonzero affine relation among the limiting spherical sites. -/
theorem active_no_collision [CompactSpace M]
    (ht0 : Tendsto t (l : Filter ι) (𝓝 0))
    (B : ∀ i, Sample (range R.emb) (2*n) δ (t i))
    (ha : ∀ i, a i ∈ range R.emb) (hv : ∀ i j, (B i).Active (a i) (v i j))
    (hδ : 0 < δ) (hi : ∀ i, Injective (v i))
    {α β : ι → ModelSpace (2*n)}
    (hα : ∀ i, α i ∈ simplex (2*n)) (hβ : ∀ i, β i ∈ simplex (2*n))
    (he : ∀ i, R.param ((B i).f ∘ v i) (α i) = R.param ((B i).f ∘ v i) (β i))
    (hne : ∀ i, α i ≠ β i) : False := by
  obtain ⟨x,u,hx,hu,hfix⟩ := R.active_scaled_limit ht0 B ha hv
  obtain ⟨hn,hl⟩ := Sample.active_limit B (v:=v) (x:=a) ht0 hδ
    (Eventually.of_forall fun i => ⟨hi i,hv i⟩) hu
  have ht : ∀ᶠ i in (l : Filter ι), 0 < t i := Eventually.of_forall fun i => (B i).pos
  let w : ι → Fin (2*n+1) → E := fun i => (B i).f ∘ v i
  have hw := scaled_vertices_tendsto (v:=w) ht ht0 hx hu
  have hD := (R.contDiffAt_proj (y:=R.emb x) ⟨x,rfl⟩).hasStrictFDerivAt_fderiv (by simp)
  have he' : ∀ᶠ i in (l : Filter ι), R.proj (blend (w i) (α i)) = R.proj (blend (w i) (β i)) :=
    Eventually.of_forall fun i => congrArg R.emb (he i)
  obtain ⟨c,hc,hs,hz⟩ := Scaled.single_collision (v:=w) (α:=α) (β:=β) ht hu hD hfix
    (tendsto_blend hw hα) (tendsto_blend hw hβ) he' (Eventually.of_forall hne)
  exact hc (funext (NetPacking.coeff_zero_of_spherical_lift hn hl c hs hz))

theorem all_injective [CompactSpace M] (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ B : Sample (range R.emb) (2*n) δ t, R.AllInjective B := by
  apply eventually_of_ultra
  intro l t ht0 B bad
  unfold AllInjective at bad
  choose v hv using fun i => not_forall.mp (bad i)
  have hy := fun i => not_imp.mp (hv i)
  choose a ha h using fun i => (hy i).1.2
  have hz (i : ℕ) : ∃ α ∈ simplex (2*n), ∃ β ∈ simplex (2*n),
      R.param ((B i).f ∘ v i) α = R.param ((B i).f ∘ v i) β ∧ α ≠ β := by
    by_contra! hn
    exact (hy i).2 (fun {α} hα {β} hβ he => hn α hα β hβ he)
  choose α hα β hβ he hne using hz
  exact R.active_no_collision (v:=v) ht0 B ha h hδ (fun i => (hy i).1.1) hα hβ he hne

end ANNS.ChapterIII.IntersectionCup.SmoothRetract
