module

public import ANNS.ChapterIII.TowerCurveOrCrossing

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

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
section Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- In a compact Hausdorff space, separate a component from the complement
of an open neighbourhood by finitely many clopen sets. -/
theorem component_shrink [CompactSpace X] {x : X} {V : Set X}
    (hv : IsOpen V) (h : connectedComponent x ⊆ V) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ U ⊆ V := by
  let ι := {U : Set X // IsClopen U ∧ x ∈ U}
  have a : Vᶜ ⊆ ⋃ i : ι, i.valᶜ := by
    intro z hz
    by_contra hn
    apply hz
    apply h
    rw [connectedComponent_eq_iInter_isClopen]
    apply mem_iInter.mpr
    intro i
    exact not_not.mp (fun hu => hn (mem_iUnion.mpr ⟨i,hu⟩))
  obtain ⟨F,hF⟩ := hv.isClosed_compl.isCompact.elim_finite_subcover
    (fun i : ι => i.valᶜ) (fun i => i.property.1.isClosed.isOpen_compl) a
  refine ⟨⋂ i ∈ F, i.val, F.finite_toSet.isClopen_biInter (fun i _ => i.property.1),
    mem_iInter₂.mpr (fun i _ => i.property.2),?_⟩
  intro z hz
  by_contra hn
  obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hF hn)
  exact hz' (mem_iInter₂.mp hz i hi)

/-- For a closed subset of a locally compact Hausdorff space, a compact
connected component has a basis of relatively clopen compact neighbourhoods.
No local connectedness or local finiteness of the family is assumed. -/
theorem compact_trace [LocallyCompactSpace X] {x : X} {S V : Set X}
    (hs : IsClosed S) (hx : x ∈ S) (hc : IsCompact (connectedComponentIn S x))
    (hv : IsOpen V) (h : connectedComponentIn S x ⊆ V) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ⊆ V ∧ IsCompact (S ∩ O) := by
  obtain ⟨W,hw,hwx,hwv,hk⟩ := exists_open_between_and_isCompact_closure hc hv h
  let K := closure W ∩ S
  have hK : IsCompact K := hk.inter_right hs
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have xw := hwx (mem_connectedComponentIn hx)
  have xk : x ∈ K := ⟨subset_closure xw,hx⟩
  have incl : connectedComponent (⟨x,xk⟩ : K) ⊆ Subtype.val ⁻¹' W := by
    rw [← image_subset_iff,← connectedComponentIn_eq_image xk]
    exact (connectedComponentIn_mono _ inter_subset_right).trans hwx
  obtain ⟨U,hu,hxu,us⟩ := component_shrink (hw.preimage continuous_subtypeVal) incl
  obtain ⟨A,ha,ea⟩ := isOpen_induced_iff.mp hu.isOpen
  refine ⟨A ∩ W,ha.inter hw,⟨show (⟨x,xk⟩ : K) ∈ Subtype.val ⁻¹' A from ea.ge hxu,xw⟩,
    inter_subset_right.trans (subset_closure.trans hwv),?_⟩
  have eq : S ∩ (A ∩ W) = Subtype.val '' U := by
    apply Subset.antisymm
    · rintro z ⟨zs,za,zw⟩
      exact ⟨⟨z,subset_closure zw,zs⟩,ea.le za,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨z.property.2,ea.ge hz,us hz⟩
  rw [eq]
  exact hu.isClosed.isCompact.image continuous_subtypeVal

end Topology
end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
