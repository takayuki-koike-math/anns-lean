module

public import ANNSUedaBridge.JetCohomologyCenter

/-! # ANNS IV.2.28. The natural map of formula (283) -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


open FormalSpace
variable {J : DefiningIdeal R}

abbrev completed (J : DefiningIdeal R) (M : Sh R) :=
  (additive (object J)).obj (sheaf J M)

abbrev jets (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :=
  Powers.inverseSystem J M ⋙ groups J.base q

variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)

def comparisonMap (q : ℕ) :
    (groups J.base q).obj (completed J M) ⟶ limit (jets J M q) :=
  (groups J.base q).map (Powers.limitIso h hj hm).hom ≫
    limit.post (Powers.inverseSystem J M) (groups J.base q)

theorem comparison_proj (q n : ℕ) :
    comparisonMap h hj hm q ≫ limit.π (jets J M q) (op n) =
      (groups J.base q).map ((Powers.analyticCone h hj hm).π.app (op n)) := by
  rw [comparisonMap,Category.assoc,limit.post_π,← Functor.map_comp,Powers.limitIso_proj]

theorem comparison_iso (k : IsCompact J.support) (q : ℕ) :
    IsIso (comparisonMap h hj hm q) := by
  have := center_post h hj hm k q
  unfold comparisonMap
  infer_instance

/-- Formula (283), with the actual completion on the left and the system
of inverse images of the analytic quotients on the right. -/
def equation_283 (k : IsCompact J.support) (q : ℕ) :
    (groups J.base q).obj (completed J M) ≅ limit (jets J M q) :=
  have := comparison_iso h hj hm k q
  asIso (comparisonMap h hj hm q)

theorem equation_283_proj (k : IsCompact J.support) (q n : ℕ) :
    (equation_283 h hj hm k q).hom ≫ limit.π (jets J M q) (op n) =
      (groups J.base q).map ((Powers.analyticCone h hj hm).π.app (op n)) :=
  comparison_proj h hj hm q n

end JetCohomology
end ANNS.ChapterIV.SteinLimit
