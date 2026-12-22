module

public import ANNSUedaBridge.FormalSpaceStalkSquare
public import ANNSUedaBridge.FormalSpaceCompatible

/-! # ANNS IV.2.18. The formal completion receives a compatible family of closed embeddings -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace FormalSpace
open JetStage


variable {A B : Opens J.base} {p : J.base}

variable (J)

set_option maxHeartbeats 218000

theorem projectMap_compatible (h : m ≤ n) :
    JetStage.inclusion J h ≫ projectMap J n = projectMap J m :=
  JetStage.square (JetStage.inclusion J h) (projectMap J n) (projectMap J m)
    (fun q => centerPoint J n (center J m q)) (fun q => centerPoint_map J h (center J m q))
      (fun _ => rfl) (fun q a => same_projection J h (center J m q) a)

open CategoryTheory.Limits
def cocone : Cocone (spaces J) where
  pt := object J
  ι :=
    { app := projectMap J
      naturality := by
        intro m n i
        exact (projectMap_compatible J i.le).trans (Category.comp_id _).symm }

theorem projectMap_inducing (n : ℕ) : Topology.IsInducing (projectMap J n).val.base :=
  (Homeomorph.setCongr (thick_support J n)).isInducing

theorem projectMap_cover (n : ℕ) : Surjective (projectMap J n).val.base :=
  (Homeomorph.setCongr (thick_support J n)).surjective

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
