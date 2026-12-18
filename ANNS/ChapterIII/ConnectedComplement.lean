module

public import ANNS.ChapterIII.RegularIdentity
public import ANNS.ChapterIII.CrossingClosures

/-! # ANNS III.2.45. The complement of a proper analytic subset of a connected complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

theorem complement_dense (h : IsComplexSpace R) (he : E ⊆ regularSet R) (ho : IsOpen E)
    (hc : IsPreconnected E) (ha : AnalyticSubset R A) (hn : ¬ E ⊆ A) :
    E ⊆ closure (E \ A) := by
  intro z hz
  have hi : z ∉ interior A :=
    fun h' ↦ hn ((propagate h he hc ha hz h').trans interior_subset)
  obtain ⟨U,_,hu,hsub,_,hd⟩ := avoiding h (he hz) ha hi (ho.mem_nhds hz)
  have he' : (regularSet R \ A) ∩ U ⊆ E \ A := fun _ hw ↦ ⟨hsub hw.2,hw.1.2⟩
  exact closure_mono he' (hd hu)

theorem complement_connected (h : IsComplexSpace R) (he : E ⊆ regularSet R) (ho : IsOpen E)
    (hc : IsPreconnected E) (ha : AnalyticSubset R A) (hn : ¬ E ⊆ A) :
    IsConnected (E \ A) := by
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  refine ⟨⟨x,hx,hx'⟩,?_⟩
  intro G H hg hh hu hG hH
  obtain ⟨p,hp,hpg,hph⟩ := Parametrization.common_boundary hc sdiff_subset
    (complement_dense h he ho hc ha hn) hu hG hH
  have hi : p ∉ interior A :=
    fun h' ↦ hn ((propagate h he hc ha hp h').trans interior_subset)
  obtain ⟨V,hv,hpv,hs,hk,_⟩ := avoiding h (he hp) ha hi (ho.mem_nhds hp)
  have hw : (regularSet R \ A) ∩ V ⊆ E \ A := fun _ hw ↦ ⟨hs hw.2,hw.1.2⟩
  have meet (L : Set R.space) (hp' : p ∈ closure ((E \ A) ∩ L)) :
      ((regularSet R \ A) ∩ V ∩ L).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp hp').and_eventually
      (hv.eventually_mem hpv)).exists
    exact ⟨z,⟨⟨he hz.1.1,hz.1.2⟩,hz'⟩,hz.2⟩
  obtain ⟨q,hq,hq'⟩ := hk.isPreconnected G H hg hh (hw.trans hu) (meet G hpg) (meet H hph)
  exact ⟨q,hw hq,hq'⟩

theorem manifold_complement (h : IsComplexManifold R) [ConnectedSpace R.space]
    (ha : AnalyticSubset R A) (hn : A ≠ univ) :
    interior A = ∅ ∧ Dense Aᶜ ∧ IsConnected Aᶜ := by
  have hs : (univ : Set R.space) ⊆ regularSet R := (manifold_regular h).ge
  have hr := example_2_31_i h
  have hc := (isConnected_univ (α := R.space)).isPreconnected
  have he := mt univ_subset_iff.mp hn
  refine ⟨eq_empty_of_forall_notMem fun p hp ↦ ?_,?_,?_⟩
  · exact he ((propagate hr hs hc ha (mem_univ p) hp).trans interior_subset)
  · simpa only [Set.compl_eq_univ_sdiff] using
      (show Dense (univ \ A) from fun p ↦
        complement_dense hr hs isOpen_univ hc ha he (mem_univ p))
  simpa only [Set.compl_eq_univ_sdiff] using
    complement_connected hr hs isOpen_univ hc ha he

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
