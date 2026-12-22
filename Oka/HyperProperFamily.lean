module

public import Oka.HyperSupportFamily

/-! Proper and compact families of cohomology supports, and passage to each cohomology object. -/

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
variable {K L : DerivedCategory.Plus (SheafOfModules.{0} R)}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}

omit [HasDerivedCategory.{w} (SheafOfModules.{0} R)] in
theorem closed_restrict {E F : Set X} (p : IsProperMap (fun x : E => f x.val))
    (c : IsClosed F) (i : F ⊆ E) : IsProperMap (fun x : F => f x.val) := by
  have j : Topology.IsClosedEmbedding (Set.inclusion i) :=
    Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal c.isClosedEmbedding_subtypeVal
  exact p.comp j.isProperMap

def properFamily (f : TopCat.of X ⟶ TopCat.of Y) : SupportFamily X where
  accepts E := IsProperMap (fun x : E => f x.val)
  empty := by
    apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    refine ⟨f.hom.continuous.comp continuous_subtypeVal,?_,?_⟩
    · intro E _
      rw [Set.eq_empty_of_isEmpty E,image_empty]
      exact isClosed_empty
    · intro y
      exact (Set.toFinite _).isCompact
  subset := closed_restrict
  union := SupportTrace.proper_union

def compactFamily (X : Type) [TopologicalSpace X] : SupportFamily X where
  accepts := IsCompact
  empty := isCompact_empty
  subset := fun e c i => e.of_isClosed_subset c i
  union := fun e c => e.union c

theorem each_proper (p : (properFamily f).onLocal R K) (i : ℤ) :
    ProperSupport f (coh K i) :=
  (properFamily f).subset p.2 (support_closed _) (each_support K i)

theorem each_compact (h : (compactFamily X).onLocal R K) (i : ℤ) :
    IsCompact (moduleSupport (coh K i)) :=
  (compactFamily X).subset h.2 (support_closed _) (each_support K i)

theorem compact_iff :
    (compactFamily X).onLocal R K ↔ (∃ n : ℤ, K.IsLE n) ∧ ∀ i, IsCompact (moduleSupport (coh K i)) := by
  refine ⟨fun h => ⟨bounded_of_compact K h.1 h.2,each_compact h⟩,?_⟩
  rintro ⟨⟨n,b⟩,c⟩
  exact ⟨local_of_upper K n,compact_total K n c⟩
end Oka.Grauert.Hyper
