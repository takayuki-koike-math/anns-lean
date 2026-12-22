module

public import ANNSUedaBridge.PerezExternalTrace

/-! # ANNS III.3.23(ii). A common annulus for the extended maps -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {A F : ℕ → OpenPartialHomeomorph ℂ ℂ} {H f : OpenPartialHomeomorph ℂ ℂ}
    {d M : ℝ} {W V : Set ℂ}

/-- The pair of local representatives can be chosen on one fixed annulus.
Only the eventual terms of the exterior family are required to be defined. -/
def CommonAnnulus (F A : ℕ → OpenPartialHomeomorph ℂ ℂ)
    (f H : OpenPartialHomeomorph ℂ ℂ) (P : ℕ → CirclePair) (p : CirclePair) : Prop :=
  ∃ (r : ℝ) (J : ℕ → ℂ → ℂ) (G : ℂ → ℂ), 1 < r ∧
    p.Continues f H G r ∧ (∀ᶠ i in atTop, (P i).Continues (F i) (A i) (J i) r) ∧
    TendstoLocallyUniformlyOn J G atTop (ANNS.AnnularCauchy.annulus r⁻¹ r) ∧
    TendstoUniformly (fun i => ((P i).map : Circle → Circle)) p.map atTop ∧
    Tendsto (fun i => (P i).number) atTop (𝓝 p.number)

/-- Convergence for the specified germs, without a common initial width. -/
theorem common_annulus_of_charts
    (hh : ∀ i, ExteriorHolomorphic (K i) (A i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hH : ExteriorHolomorphic V H)
    (ht : TendstoLocallyUniformlyOn (fun i z => A i z) H atTop {z : ℂ | 1 < ‖z‖})
    (hi : TendstoLocallyUniformlyOn (fun i y => (A i).symm y) H.symm atTop H.target)
    (ho : IsOpen W) (hv : V ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (he : f '' V = V)
    (hl : ∀ᶠ i in atTop, (K i : Set ℂ) ⊆ W ∧ W ⊆ (F i).source ∧
      AnalyticOnNhd ℂ (F i) W ∧ F i '' (K i : Set ℂ) = (K i : Set ℂ))
    (hc : TendstoLocallyUniformlyOn (fun i z => F i z) f atTop W)
    {P : ℕ → CirclePair} {p : CirclePair}
    (hp : p.Represents f H) (hP : ∀ᶠ i in atTop, (P i).Represents (F i) (A i)) :
    CommonAnnulus F A f H P p := by
  have hm : 0 ≤ M := by simpa using mem_closedBall.mp (hs 0 (hk 0))
  have sub : closedBall (0 : ℂ) M ⊆ ball 0 (M + 1) := closedBall_subset_ball (by linarith)
  obtain ⟨r,pr,a,b,c⟩ := common_outer_branches (K := fun i => (K i : Set ℂ))
    hh hk (by positivity : 0 < M + 1) (fun i => (hs i).trans sub) hH ht hi ho hv hw hf he hl hc
  obtain ⟨u,v⟩ := CircleKAM.reflected_convergence
    (g := fun i => (P i).map) (H := fun i => (P i).direct)
    (G := fun i => CircleKAM.exteriorMap (F i) (A i)) (J := p.direct) (f := p.map)
    b a c (hP.mono fun i e => ⟨(P i).front,e⟩) ⟨p.front,hp⟩
  refine ⟨r,fun i => (P i).reflection (F i) (A i),p.reflection f H,pr,
    CirclePair.continues hp a,?_,u,v,lemma_3_2_unit_continuity p.positive
      (fun i => (P i).positive) v⟩
  filter_upwards [hP,b] with i h k
  exact CirclePair.continues h k

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
