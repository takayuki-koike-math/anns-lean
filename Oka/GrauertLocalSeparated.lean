module

public import Oka.GrauertLocalCoherence

/-! Open subspaces inherit the atlas without any ambient separation assumption. Compact sets whose points separate in the ambient topology have Hausdorff open neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}

theorem Atlas.open_atlas (a : Atlas A) (U : Opens X) : Atlas (onOpen A U) := by
  apply LocalEmbeddings.atlas_of_local
  intro x
  obtain ⟨D,h,d,v,p⟩ := a.presentations x.val
  let W := down U D
  have i : up U W ≤ D := Open.cut U D
  exact ⟨W,h,d,_,(nested_chart A U W).presentation ((chart_of_le A i).presentation p)⟩

theorem Atlas.hausdorff_near (a : Atlas A) {K : Set X} (c : IsCompact K)
    (l : K.Pairwise (fun x y => Disjoint (𝓝 x) (𝓝 y))) :
    ∃ U : Opens X, K ⊆ U ∧ T2Space U := by
  let G : Set (X × X) := {v | v.1 = v.2 ∨ Disjoint (𝓝 v.1) (𝓝 v.2)}
  have z : K ×ˢ K ⊆ interior G := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases e : x = y
    · subst y
      obtain ⟨V,_,v,_,_,_⟩ := a.small_stein x ⊤ trivial
      apply Filter.mem_of_superset (prod_mem_nhds (V.isOpen.mem_nhds v) (V.isOpen.mem_nhds v))
      rintro ⟨r,s⟩ ⟨hr,hs⟩
      by_cases t : r = s
      · exact Or.inl t
      let w := V.isOpen.isOpenEmbedding_subtypeVal
      have d : Disjoint (𝓝 (⟨r,hr⟩ : V)) (𝓝 (⟨s,hs⟩ : V)) :=
        disjoint_nhds_nhds.mpr (fun k => t (congrArg Subtype.val k))
      have m := (Filter.disjoint_map w.injective).mpr d
      rw [w.map_nhds_eq,w.map_nhds_eq] at m
      exact Or.inr m
    · obtain ⟨P,i,Q,j,d⟩ := Filter.disjoint_iff.mp (l hx hy e)
      apply Filter.mem_of_superset (prod_mem_nhds (interior_mem_nhds.mpr i)
        (interior_mem_nhds.mpr j))
      rintro ⟨r,s⟩ ⟨hr,hs⟩
      exact Or.inr (Filter.disjoint_iff.mpr ⟨P,mem_interior_iff_mem_nhds.mp hr,
        Q,mem_interior_iff_mem_nhds.mp hs,d⟩)
  obtain ⟨P,Q,i,j,v,w,r⟩ := generalized_tube_lemma c c isOpen_interior z
  let U : Opens X := ⟨P ∩ Q,i.inter j⟩
  refine ⟨U,Set.subset_inter v w,t2Space_iff_disjoint_nhds.mpr ?_⟩
  intro x y n
  have d : Disjoint (𝓝 x.val) (𝓝 y.val) :=
    (show x.val = y.val ∨ _ from interior_subset
      (r (a := (x.val,y.val)) ⟨x.property.1,y.property.2⟩)).resolve_left
      (fun k => n (Subtype.ext k))
  exact (continuous_subtypeVal.tendsto x).disjoint d (continuous_subtypeVal.tendsto y)
end Oka.Grauert
