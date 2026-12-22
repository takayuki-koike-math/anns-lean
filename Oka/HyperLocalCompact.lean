module

public import Oka.HyperLocalFunctor

/-! Closedness of the union of supports under local boundedness, and global boundedness when this union is compact. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka.Transfer Oka.AnalyticSheaf Oka.Stein Oka.Grauert Oka.Grauert.Hyper Oka Oka.Grauert.Ringed Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
open scoped Topology
universe w
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable [HasDerivedCategory.{w} (SheafOfModules.{0} R)]
variable (K : DerivedCategory.Plus (SheafOfModules.{0} R))

theorem total_closed (h : locallyBounded R K) : IsClosed (totalSupport K) := by
  obtain ⟨l,k⟩ := K.property
  let _ := (DerivedCategory.Plus.isGE_ι_obj_iff K l).mp k
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x e
  obtain ⟨U,i,u,b⟩ := h x
  let Z := ⋃ j ∈ Set.Icc l u, moduleSupport (coh K j)
  have a : IsClosed Z := (Set.finite_Icc l u).isClosed_biUnion (fun j _ => support_closed _)
  have v : x ∈ Zᶜ := fun t => e ((iUnion₂_subset (fun j _ => each_support K j)) t)
  refine mem_of_superset (inter_mem (U.isOpen.mem_nhds i) (a.isOpen_compl.mem_nhds v)) ?_
  rintro y ⟨w,r⟩ t
  obtain ⟨j,m⟩ := mem_iUnion.mp t
  rcases lt_or_ge j l with g|g
  · rw [Leray.zero_support.mp (K.isZero_homology_of_isGE l j g)] at m
    exact m.elim
  rcases le_or_gt j u with d|d
  · exact r (mem_iUnion₂.mpr ⟨j,⟨g,d⟩,m⟩)
  · exact zeroOn_iff.mp (b j d) w m

theorem bounded_of_compact (h : locallyBounded R K) (c : IsCompact (totalSupport K)) :
    ∃ n : ℤ, K.IsLE n := by
  obtain ⟨U,i,n,b⟩ := local_compact K h c
  refine ⟨n,(Hyper.le_iff K n).mpr (fun j e => Leray.zero_support.mpr ?_)⟩
  exact eq_empty_of_forall_notMem (fun _ t =>
    zeroOn_iff.mp (b j e) (i (each_support K j t)) t)

theorem bounded_on_compact [CompactSpace X] (h : locallyBounded R K) :
    ∃ n : ℤ, K.IsLE n :=
  bounded_of_compact K h (total_closed K h).isCompact

theorem local_iff [CompactSpace X] : locallyBounded R K ↔ ∃ n : ℤ, K.IsLE n :=
  ⟨bounded_on_compact K,by rintro ⟨n,t⟩; exact local_of_upper K n⟩
end Oka.Grauert.Hyper
