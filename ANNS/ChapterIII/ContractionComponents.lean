module

public import ANNS.ChapterIII.ContractionDimension
public import ANNS.ChapterIII.ExclusiveComponents

/-! # ANNS III.2.183. Components of the exceptional set and its maximality -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {f : R ⟶ T} (h : IsComplexSpace R)
open Filter
open scoped Topology
variable {Z A : Set R.space}
variable (p : IsContraction f)

/-- A point of a connected set with a neighbourhood meeting the set in
    finitely many points must be its only point. -/
theorem isolated_in_connected {D : Type} [TopologicalSpace D] [T1Space D]
    {B F : Set D} {x : D} (c : _root_.IsPreconnected B) (t : F.Finite) (hx : x ∈ B)
    (l : ∀ᶠ y in 𝓝 x, y ∈ B → y ∈ F) : B ⊆ {x} := by
  have m : ∀ᶠ y in 𝓝 x, y ∈ B → y = x := by
    have u : x ∈ (F \ {x})ᶜ := fun a => a.2 rfl
    filter_upwards [l,t.sdiff.isClosed.isOpen_compl.mem_nhds u] with y h hy b
    exact Classical.byContradiction fun j => hy ⟨h b,j⟩
  obtain ⟨U,i,o,q⟩ := mem_nhds_iff.mp m
  intro y hy
  by_contra r
  have a : B ⊆ U ∪ {x}ᶜ := fun z _ => or_iff_not_imp_right.mpr fun t =>
    (show z = x from not_not.mp t).symm ▸ q
  obtain ⟨z,hz,hu,hj⟩ := c U {x}ᶜ o isClosed_singleton.isOpen_compl a
    ⟨x,hx,q⟩ ⟨y,hy,r⟩
  exact hj (i hu hz)

namespace IsContraction
include h p

theorem connected_component (hx : x ∈ exceptional f) :
    connectedComponentIn (exceptional f) x = f.val.base ⁻¹' {f.val.base x} := by
  let := p.complex.hausdorff
  let C := connectedComponentIn (exceptional f) x
  have c : _root_.IsPreconnected (f.val.base '' C) :=
    isPreconnected_connectedComponentIn.image _ p.proper.continuous.continuousOn
  have t : f.val.base '' C ⊆ exceptionalValues f := image_subset_iff.mpr
    (connectedComponentIn_subset _ _)
  have z := isolated_in_connected (D := T.space) c p.finite
    (mem_image_of_mem _ (mem_connectedComponentIn hx)) (.of_forall fun _ hz => t hz)
  apply Set.Subset.antisymm
  · exact image_subset_iff.mp z
  exact (p.connected h _).2.subset_connectedComponentIn rfl fun y hy =>
    show f.val.base y ∈ exceptionalValues f from
      (show f.val.base y = f.val.base x from hy).symm ▸ (show f.val.base x ∈ exceptionalValues f from hx)

theorem component_infinite (u : Z ∈ Components.components R (exceptional f)) :
    Z.Infinite := by
  let := h.hausdorff
  intro t
  obtain ⟨x,hx⟩ := u.1.2.1.1
  obtain ⟨y,_,hy,e⟩ := Weil.exclusive h (p.analytic h) u hx (univ_mem : univ ∈ 𝓝 x)
  have m : f.val.base y ∈ exceptionalValues f := u.1.2.2 hy
  have l : ∀ᶠ z in 𝓝 y, z ∈ f.val.base ⁻¹' {f.val.base y} → z ∈ Z := by
    filter_upwards [setGerm_eq.mp e] with z hz hzy
    apply (show z ∈ exceptional f ↔ z ∈ Z from hz).mp
    change f.val.base z ∈ exceptionalValues f
    rwa [show f.val.base z = f.val.base y from hzy]
  exact m ((finite_singleton y).subset (isolated_in_connected (D := R.space)
    (p.connected h _).2 t rfl l))

theorem component_positive (u : Z ∈ Components.components R (exceptional f)) :
    0 < Dimension.dim (vanishing R Z).object :=
  (positive_iff_infinite h u.1.1 (p.compact.of_isClosed_subset
    (analytic_closed u.1.1) u.1.2.2)).mpr (p.component_infinite h u)

/-- The precise union of compact irreducible analytic subsets of positive dimension. -/
theorem maximal :
    exceptional f = ⋃₀ {Z : Set R.space | IsCompact Z ∧ AnalyticSubset R Z ∧
      Components.Irreducible R Z ∧ 0 < Dimension.dim (vanishing R Z).object} := by
  ext x
  constructor
  · intro hx
    obtain ⟨Z,u,t⟩ := mem_sUnion.mp ((Components.cover h (p.analytic h)).ge hx)
    exact mem_sUnion.mpr ⟨Z,⟨p.compact.of_isClosed_subset (analytic_closed u.1.1) u.1.2.2,
      u.1.1,u.1.2.1,p.component_positive h u⟩,t⟩
  · intro hx
    obtain ⟨Z,⟨k,a,u,v⟩,t⟩ := mem_sUnion.mp hx
    exact compact_positive h p.toIsReduction a k u v t
end IsContraction

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

