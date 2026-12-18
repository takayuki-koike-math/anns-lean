module

public import Oka.SmoothLocusChart
public import Oka.NormalizeNormalDomain
public import Oka.NormalizeEmbedded
public import Oka.AnalyticSpaceBaseFlatRange

/-! A closed chart of full dimension is an isomorphism on local rings and has interior image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize Cartan AnalyticGerm
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}
variable {I : Type} [Fintype I] {V : Opens (Coordinates.space I)}

theorem euclidean_domain (p : Coordinates.space I) : IsDomain ((Coordinates.space I).LocalRing p) :=
  (regular_normal (open_reg_subspace isOpen_univ p)).domain (Coordinates.space I).atlas

theorem patch_domain (p : OpenPart.space V) : IsDomain ((OpenPart.space V).LocalRing p) := by
  let j := OpenPart.inclusion V
  let _ := euclidean_domain (j.base p)
  let e := RingEquiv.ofBijective (j.stalkMap p) ((OpenPart.immersion V).stalk p)
  exact e.symm.injective.isDomain e.symm

theorem bijective {j : X ⟶ OpenPart.space V} (c : ClosedImmersion j)
    (k : (Fintype.card I : WithBot ℕ∞) ≤ localDim X.A univ x) :
    Function.Bijective (j.stalkMap x) := by
  let _ := patch_domain (j.base x)
  refine ⟨injective_of_surjective (n := Fintype.card I) (j.stalkMap x) (c.onto x) ?_ ?_,c.onto x⟩
  · have b := bound (X := OpenPart.space V) (j.base x)
    rw [dimension] at b
    exact b.trans (Nat.cast_le.mpr ((OpenPart.dimension V (j.base x)).le.trans
      (Coordinates.dimension_le _)))
  · rwa [dimension] at k

theorem interior_reg {j : X ⟶ OpenPart.space V} (c : ClosedImmersion j)
    (t : Function.Bijective (j.stalkMap x)) : x ∈ reg X.A := by
  let g := j ≫ OpenPart.inclusion V
  have a : Topology.IsOpenEmbedding (fun y : OpenPart.space V => y.val.val) :=
    isOpen_univ.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
  refine image_model g (Forster.ambient_onto j c) (a.isEmbedding.comp c.closed.isEmbedding) ?_
  have r := BaseChange.range_near c.proper x ((BaseChange.flat_iff_bijective c x).mpr t)
  exact mem_of_superset (a.isOpenMap.image_mem_nhds r) (by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,rfl⟩)
end Oka.Grauert.AnalyticSpace.SmoothLocus
