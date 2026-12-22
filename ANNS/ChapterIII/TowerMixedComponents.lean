module

public import ANNS.ChapterIII.TowerComponentModels
public import ANNS.ChapterIII.TowerComponentHypersurface
public import ANNS.ChapterIII.MarkedLocalHypersurfaceTheorem

/-! # ANNS III.2.72. Isolated hypersurfaces and mixed singularity models -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods
open AnalyticGeometry.Codimension Dimension

theorem compact_piece (h : IsComplexSpace R) (hr : Reduced R)
    {x : R.space} (hx : x ∈ singular R)
    (hc : IsCompact (connectedComponentIn (singular R) x))
    (g : ∀ y ∈ connectedComponentIn (singular R) x, HypersurfaceAt R y) :
    ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
      connectedComponentIn (singular R) x ⊆ range i.val.base ∧
      Parallel.Resolvable T := by
  obtain ⟨U,_,_,e⟩ := isolate_component h hx isOpen_univ (subset_univ _)
  let i := R.inclusion U
  have sub : singular R ∩ (U : Set R.space) ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact inter_subset_right
  have hs := compact_preimage_open i sub (e.symm ▸ hc : IsCompact (singular R ∩ (U : Set R.space)))
  have u : i.val.base ⁻¹' (U : Set R.space) = univ := eq_univ_of_forall fun z => z.property
  rw [preimage_inter,SingularLocus.preimage_open i,u,inter_univ] at hs
  refine ⟨_,i,inferInstance,e.ge.trans sub,Parallel.of_finite (Marked.locally_hypersurface_2_72
    (space_out i h) (ReducedFunctions.reduced_open i hr) hs ?_)⟩
  intro z hz
  have a : i.val.base z ∈ singular R := by
    change z ∈ i.val.base ⁻¹' singular R
    rwa [SingularLocus.preimage_open]
  obtain ⟨S,j,hj,b,N,c,p,w⟩ := pull_hypersurface_at i h hr z (g _ (e.le ⟨a,z.property⟩))
  exact ⟨S,N,j,c,hj,b,p,w⟩

/-- Compactness is needed only for singular components containing a
non-normal-crossing point without an independently resolved isolated germ. -/
theorem component_cases (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, Spot R x ∨ Parallel.LocalModel R x ∨
      (IsCompact (connectedComponentIn (singular R) x) ∧ HypersurfaceAt R x)) :
    Parallel.Resolved R := by
  apply (by_components h hr).mpr
  intro x hx
  let C := connectedComponentIn (singular R) x
  have sub : C ⊆ singular R := connectedComponentIn_subset _ _
  by_cases a : ∃ y ∈ C, Spot R y
  · obtain ⟨y,hy,b⟩ := a
    have eq := isolated_component h hy b
    obtain ⟨U,hu,_,p⟩ := b
    refine ⟨_,R.inclusion U,inferInstance,?_,p⟩
    rw [OpenLift.incl_range,eq]
    exact singleton_subset_iff.mpr hu
  have alt (y) (hy : y ∈ C) := (g y (sub hy)).resolve_left (fun b => a ⟨y,hy,b⟩)
  by_cases k : IsCompact C
  · refine compact_piece h hr hx k fun y hy => ?_
    exact (alt y hy).elim hyp_of_normal And.right
  have all (y) (hy : y ∈ C ∩ singular R) : Parallel.LocalModel R y := by
    apply (alt y hy.1).resolve_right
    intro b
    apply k
    unfold C
    rw [connectedComponentIn_eq hy.1]
    exact b.1
  obtain ⟨hs,b⟩ := Parallel.near_set h hr all
  refine ⟨_,R.inclusion _,inferInstance,?_,b.witness⟩
  rw [OpenLift.incl_range]
  exact hs

theorem mixed_components (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, localDim R x ≤ 1 ∨ Parallel.LocalModel R x ∨
      (IsCompact (connectedComponentIn (singular R) x) ∧ HypersurfaceAt R x)) :
    Parallel.Resolved R :=
  component_cases h hr fun x hx => (g x hx).imp_left (curve_spot h hr hx)

end Neighbourhoods


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
