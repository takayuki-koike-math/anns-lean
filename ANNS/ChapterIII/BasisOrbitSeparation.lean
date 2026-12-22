module

public import ANNS.ChapterIII.BasisDistinct

/-! # The orbit quotient of an invariant open set is Hausdorff. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] {V : Opens (I → Z)}
    {m : V → W} {G : Subgroup (Equiv.Perm I)}

namespace Relabel
variable (Q : Relabel G V m)
include Q

theorem open_quotient (hq : IsQuotientMap m) : IsOpenMap m := by
  intro U hu
  apply hq.isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨x,hx,e⟩
  obtain ⟨π,hπ,h⟩ := (Q.orbit y x).mp e.symm
  refine ⟨Q.permute π hπ ⁻¹' U,fun z hz => ⟨_,hz,Q.on_fiber π hπ z⟩,
    hu.preimage (Q.continuous π hπ),?_⟩
  change Q.permute π hπ y ∈ U
  exact (show Q.permute π hπ y = x from Subtype.ext h).symm ▸ hx

variable [T2Space Z] [Finite I]

omit [TopologicalSpace W] in
theorem closed_orbit : IsClosed {p : V × V | m p.1 = m p.2} := by
  have e : {p : V × V | m p.1 = m p.2} =
      ⋃ π ∈ (G : Set (Equiv.Perm I)),{p : V × V | p.1.val ∘ π = p.2.val} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
    exact Q.orbit p.1 p.2
  rw [e]
  apply (Set.toFinite (G : Set (Equiv.Perm I))).isClosed_biUnion
  intro π hπ
  exact isClosed_eq (continuous_subtypeVal.comp ((Q.continuous π hπ).comp
    (continuous_fst : Continuous (Prod.fst : V × V → V)))) (continuous_subtypeVal.comp continuous_snd)

theorem hausdorff (hq : IsQuotientMap m) : T2Space W := by
  have ho := Q.open_quotient hq
  constructor
  intro x y he
  obtain ⟨p,rfl⟩ := hq.surjective x
  obtain ⟨q,rfl⟩ := hq.surjective y
  have hn := Q.closed_orbit.isOpen_compl.mem_nhds
    (show (p,q) ∈ {s : V × V | m s.1 = m s.2}ᶜ from he)
  rw [nhds_prod_eq] at hn
  obtain ⟨U,hU,D,hD,hd⟩ := mem_prod_iff.mp hn
  exact ⟨m '' interior U,m '' interior D,ho _ isOpen_interior,ho _ isOpen_interior,
    mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hU),
    mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr hD),
    Set.disjoint_left.mpr (by
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
      exact hd (a:=(a,b)) ⟨interior_subset ha,interior_subset hb⟩ h.symm)⟩

end Relabel
end Configuration
end ANNS.ChapterIII.SteinCover.Basis
