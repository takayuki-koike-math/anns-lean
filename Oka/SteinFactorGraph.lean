module

public import Oka.SteinFactorAffine

/-! A frame realizes the middle space as a closed subset of the base times an affine space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}
variable {s : I → C.Global}
open Cartesian


abbrev ambient (b : Atlas B) (I : Type) [Fintype I] := product b (euclidean_atlas I)
abbrev graph (k : TopCat.of W ⟶ TopCat.of Y) (s : I → C.Global) :=
  pairArrow k (coordinates C s)

theorem graph_proper [T2Space Y] [LocallyCompactSpace Y] (h : IsProperMap k)
    (s : I → C.Global) : IsProperMap (graph k s) := by
  let _ : LocallyCompactSpace (affine I) := isClosed_univ.locallyCompactSpace
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨(graph k s).hom.continuous,?_⟩
  intro K hk
  apply (h.isCompact_preimage (hk.image continuous_fst)).of_isClosed_subset
    (hk.isClosed.preimage (graph k s).hom.continuous)
  exact fun _ hx => ⟨_,hx,rfl⟩

theorem Frame.closed [T2Space Y] [LocallyCompactSpace Y] (d : Frame C B k s)
    (h : IsProperMap k) : Topology.IsClosedEmbedding (graph k s) := by
  have hp := graph_proper h s
  refine Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hp.continuous,?_,hp.isClosedMap⟩
  intro x y e
  exact d.sep x y (congrArg Prod.fst e)
    (congrArg (fun z : Y × affine I => z.2.val) e)

theorem graph_map (a : Atlas A) (b : Atlas B) (u : Map A C j)
    (v : Map C B k) (s : I → C.Global) :
    Nonempty (Map A (ambient b I) (j ≫ graph k s)) := by
  let i : (⊤ : Opens X) ≤ pre j ⊤ := fun _ _ => trivial
  let t : I → A.Global := fun n => ρ A.R i (pull u.ringMap ⊤ (s n))
  have e : pairArrow (j ≫ k) (coordinates A t) = j ≫ graph k s := by
    ext1 x
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact funext fun n => (A.res i ⟨x,trivial⟩ _).trans (u.ev (s n) _)
  rw [← e]
  exact ⟨pairMap b (euclidean_atlas I) a (u.comp v) (coordinateMap a t)⟩

def into (a : Atlas A) (b : Atlas B) (u : Map A C j) (h : FullPull A C j)
    (v : Map C B k) (s : I → C.Global) : Map C (ambient b I) (graph k s) :=
  h.descend _ (graph_map a b u v s).some
end Oka.Grauert.SteinFactor
