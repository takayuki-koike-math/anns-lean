module

public import ANNS.ChapterIII.ReductionRegularSet
public import ANNS.ChapterIII.GlobalAnalyticIdentity

/-! # ANNS III.2.45. The interior of an analytic subset is relatively closed on the reduced regular locus -/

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

theorem avoiding (h : IsComplexSpace R) (hp : p ∈ regularSet R)
    (ha : AnalyticSubset R A) (hn : p ∉ interior A) (hN : E ∈ 𝓝 p) :
    ∃ U : Set R.space, IsOpen U ∧ p ∈ U ∧ U ⊆ E ∧
      IsConnected ((regularSet R \ A) ∩ U) ∧ U ⊆ closure ((regularSet R \ A) ∩ U) := by
  have hne : ¬ setGerm R p univ ≤ setGerm R p A :=
    fun he ↦ hn (mem_interior_iff_mem_nhds.mpr
      ((Branches.set_le.mp he).mono fun _ hy ↦ hy trivial))
  obtain ⟨U,hp',hu,hc,hd⟩ := regular_avoiding h (all_analytic R) (irreducible_at h hp)
    (Branches.analytic_germ ha p) hne hN
  rw [whole_part h]
  exact ⟨U,U.isOpen,hp',hu,hc,by simpa only [univ_inter] using hd⟩

theorem interior_closed (h : IsComplexSpace R) (hp : p ∈ regularSet R)
    (ha : AnalyticSubset R A) (he : p ∈ closure (interior A)) : p ∈ interior A := by
  by_contra hn
  obtain ⟨U,ho,hp',_,_,hd⟩ := avoiding h hp ha hn univ_mem
  obtain ⟨z,hz,hU⟩ := ((mem_closure_iff_frequently.mp he).and_eventually
    (ho.eventually_mem hp')).exists
  obtain ⟨y,hy,ha'⟩ := ((mem_closure_iff_frequently.mp (hd hU)).and_eventually
    (isOpen_interior.eventually_mem hz)).exists
  exact hy.1.2 (interior_subset ha')

theorem propagate (h : IsComplexSpace R) (he : E ⊆ regularSet R) (hc : IsPreconnected E)
    (ha : AnalyticSubset R A) (hp : p ∈ E) (hp' : p ∈ interior A) : E ⊆ interior A := by
  have hs : E ⊆ interior A ∪ (closure (interior A))ᶜ :=
    fun y hy ↦ or_iff_not_imp_right.mpr fun hn ↦
      interior_closed h (he hy) ha (not_not.mp hn)
  intro z hz
  by_contra hn
  have hn' : z ∈ (closure (interior A))ᶜ := (hs hz).resolve_left hn
  obtain ⟨q,_,hq,hq'⟩ := hc _ _ isOpen_interior isClosed_closure.isOpen_compl hs
    ⟨p,hp,hp'⟩ ⟨z,hz,hn'⟩
  exact hq' (subset_closure hq)

theorem irreducible_closure (h : IsComplexSpace R) (he : E ⊆ regularSet R) (ho : IsOpen E)
    (hc : IsConnected E) : Irreducible R (closure E) := by
  obtain ⟨z,hz⟩ := hc.nonempty
  refine ⟨⟨z,subset_closure hz⟩,?_⟩
  intro A B ha hb hs
  have h1 : (⊤ : SetGerm R z) ≤ setGerm R z (A ∪ B) :=
    (Branches.set_le (A := univ)).mpr ((ho.eventually_mem hz).mono fun _ hy _ ↦ hs (subset_closure hy))
  rw [Branches.set_union] at h1
  have hh (S : Set R.space) (ha' : AnalyticSubset R S)
      (he' : (⊤ : SetGerm R z) ≤ setGerm R z S) : closure E ⊆ S := by
    have ht : z ∈ interior S := mem_interior_iff_mem_nhds.mpr
      ((Branches.set_le (R := R) (A := univ) |>.mp he').mono fun _ hy ↦ hy trivial)
    exact closure_minimal ((propagate h he hc.isPreconnected ha' hz ht).trans interior_subset)
      (analytic_closed ha')
  exact ((irreducible_at h (he hz)).cover h (Branches.analytic_germ ha z)
    (Branches.analytic_germ hb z) h1).imp (hh A ha) (hh B hb)

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
