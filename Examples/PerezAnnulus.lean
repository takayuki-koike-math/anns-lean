import ANNSUedaBridge.PerezCommonContinuity
import ANNSUedaBridge.PerezComparison265

open Function Set Metric Filter TopologicalSpace
open scoped Topology
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Perez
open ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

noncomputable section
variable {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    {A F : ℕ → OpenPartialHomeomorph ℂ ℂ} {H f : OpenPartialHomeomorph ℂ ℂ}
    {d M : ℝ} {W V : Set ℂ}

-- Use the same analytic transport as in (i), without assuming a uniform
-- lower bound on the widths of the original analytic germs.
example
    (ht : Tendsto K atTop (𝓝 L)) (hh : ∀ i, ExteriorHolomorphic (K i) (A i))
    (hk : ∀ i, (0 : ℂ) ∈ K i) (hs : ∀ i, (K i : Set ℂ) ⊆ closedBall 0 M)
    (hd : 0 < d) (hb : ∀ i, d ≤ Metric.diam (K i : Set ℂ))
    (hH : ExteriorHolomorphic (fill (L : Set ℂ)) H)
    (hn : ∀ i, regularPart (A i) 0 = (‖regularPart (A i) 0‖ : ℂ))
    (hN : regularPart H 0 = (‖regularPart H 0‖ : ℂ))
    (ho : IsOpen W) (hv : (fill (L : Set ℂ)) ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (he : f '' (fill (L : Set ℂ)) = (fill (L : Set ℂ)))
    (hl : ∀ᶠ i in atTop, (K i : Set ℂ) ⊆ W ∧ W ⊆ (F i).source ∧
      AnalyticOnNhd ℂ (F i) W ∧ F i '' (K i : Set ℂ) = (K i : Set ℂ))
    (hc : TendstoLocallyUniformlyOn (fun i z => F i z) f atTop W)
    {P : ℕ → CirclePair} {p : CirclePair}
    (hp : p.Represents f H) (hP : ∀ᶠ i in atTop, (P i).Represents (F i) (A i)) :
    Tendsto (fun i => (P i).number) atTop (𝓝 p.number) := by
  obtain ⟨_,_,_,_,_,_,_,_,c⟩ :=
    lemma_3_23_ii ht hh hk hs hd hb hH hn hN ho hv hw hf he hl hc hp hP
  exact c

-- No boundary extension of the full linearization chart is needed.
example {θ R : ℝ} {φ : ℂ → ℂ} {U : Set ℂ} (e : ContactDisc f θ U φ R)
    (k : SiegelCompactum f (fill (closure (φ '' ball 0 R)))) :
    ExternalAngle f (fill (closure (φ '' ball 0 R))) θ :=
  e.external_angle k

#print axioms ANNS.ChapterIII.Dynamics.Perez.external_angle_limit
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.CommonAnnulus
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.common_annulus_of_charts
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.transport_injective
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.common_outer_branches
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.lemma_3_23_ii
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.common_annulus_exists
#print axioms ANNS.ChapterIII.Dynamics.Perez.ContactDisc.external_angle
#print axioms ANNS.ChapterIII.Dynamics.Perez.comparison_265
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair.Represents
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair.number
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair.of_exterior
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair.Continues
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair.reflection
#print axioms ANNS.ChapterIII.Dynamics.Perez.CirclePair.continues
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inner_conjugacy
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.inner_rotation
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.disk_boundary
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.boundary_action
#print axioms ANNS.ChapterIII.Dynamics.Perez.RimChange
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.change_collar
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.extend_change
#print axioms ANNS.ChapterIII.Dynamics.Perez.RimChange.map
#print axioms ANNS.ChapterIII.Dynamics.Perez.RimChange.continuous
#print axioms ANNS.ChapterIII.Dynamics.Perez.RimChange.left_inverse
#print axioms ANNS.ChapterIII.Dynamics.Perez.RimChange.orientation_side
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.change_homeomorph
#print axioms ANNS.ChapterIII.Dynamics.Perez.diskExteriorChart
#print axioms ANNS.ChapterIII.Dynamics.Perez.diskExteriorChart_holomorphic
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_invariant
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_rotation
#print axioms ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic.exterior_chart_limit
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.ring_extension_of_join
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflected_distance
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflected_annulus_bound
#print axioms ANNS.ChapterIII.Dynamics.CircleKAM.reflected_convergence
#print axioms ANNS.ChapterIII.Dynamics.Perez.hausdorff_of_eventually_mem
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_tendsto
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_exhaustion
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_rescale
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_chart
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_jordan
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_exterior
#print axioms ANNS.ChapterIII.Dynamics.Perez.subdisc_exterior_of_univalent
