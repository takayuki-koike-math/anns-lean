module

public import Oka.AnalyticSpaceRepresentCharts

/-! The topology on the points of a relative problem is final for all tests. Representable open subproblems induce open embeddings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace Problem
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}

/-- Complex points with the topology tested against all families. -/
def Points (F : Problem Y) := F.Obj pt

def plot (a : F.Obj T) (t : T) : Points F := evaluate a t

instance topology (F : Problem Y) : TopologicalSpace (Points F) where
  IsOpen U := ∀ {T : AnalyticSpace} (a : F.Obj T), IsOpen (plot a ⁻¹' U)
  isOpen_univ := fun _ => isOpen_univ
  isOpen_inter _ _ h k := fun a => (h a).inter (k a)
  isOpen_sUnion s h := by
    intro T a
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => h t ht a

theorem plot_continuous (a : F.Obj T) : Continuous (plot a) :=
  continuous_def.mpr fun _ u => u a

def projection (p : Points F) : Y := foot (F := F) p

theorem continuous_projection (F : Problem Y) : Continuous (projection (F := F)) := by
  apply continuous_def.mpr
  intro U h T a
  have e : projection ∘ plot a = (F.proj a).base := funext (foot_evaluate a)
  rw [← Set.preimage_comp,e]
  exact h.preimage (F.proj a).base.hom.continuous

namespace Chart
variable (C : Chart F)

def base : TopCat.of C.source ⟶ TopCat.of F.Points :=
  TopCat.ofHom ⟨plot C.universal,plot_continuous _⟩

def image : Opens F.Points :=
  ⟨projection ⁻¹' C.domain, C.domain.isOpen.preimage (continuous_projection F)⟩

theorem image_eq : (C.image : Set F.Points) = range C.base :=
  Set.ext fun p => (C.range_iff p).symm

theorem mem (x : C.source) : C.base x ∈ C.image := C.over x

theorem open_map : IsOpenMap C.base := by
  intro U h T a
  obtain ⟨f,e⟩ := C.local_points a
  have k : plot a ⁻¹' (C.base '' U) =
      Subtype.val '' (f.base ⁻¹' U : Set (C.region a)) := by
    ext x
    constructor
    · rintro ⟨z,hz,w⟩
      have h' : x ∈ C.region a := by
        change (F.proj a).base x ∈ C.domain
        rw [← foot_evaluate]
        exact (C.range_iff _).mp ⟨z,w⟩
      let y : C.region a := ⟨x,h'⟩
      have l : f.base y = z := C.point_injective ((e y).trans (Eq.symm w))
      exact ⟨y,show f.base y ∈ U from l.symm ▸ hz,rfl⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨f.base z,hz,e z⟩
  rw [k]
  exact (C.region a).isOpen.isOpenMap_subtypeVal _ (h.preimage f.base.hom.continuous)

theorem embedding : Topology.IsOpenEmbedding C.base :=
  .of_continuous_injective_isOpenMap C.base.hom.continuous C.point_injective C.open_map
end Chart
end Problem
end Oka.Grauert.AnalyticSpace
