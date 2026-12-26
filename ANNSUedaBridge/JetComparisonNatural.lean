module

public import ANNSUedaBridge.JetComparisonTower

/-! # ANNS IV.2.28. Naturality of the actual comparison in the coherent representative -/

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
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule



variable {J : DefiningIdeal R} (h : IsComplexSpace R) (hj : J.IsCoherent)
    (hm : Coherent M) (hn : Coherent N) (f : M ⟶ N)

theorem projections_natural (n : ℕ) :
    inducedCompletion J f ≫ (Powers.analyticCone h hj hn).π.app (op n) =
      (Powers.analyticCone h hj hm).π.app (op n) ≫ (inverseMap J f).app (op n) := by
  let _ := Powers.finite_pull h hj hn n
  apply (cancel_mono (restrictionMap J (Powers.quotient J N n))).mp
  change ((additive (object J)).map (morphism J f) ≫
      (Powers.analyticCone h hj hn).π.app (op n)) ≫ _ =
    ((Powers.analyticCone h hj hm).π.app (op n) ≫
      (invImage J).map ((additive R).map (jetMap J f n))) ≫ _
  rw [Category.assoc,Category.assoc,Powers.analytic_projection,restrictionMap_natural J (jetMap J f n),
    ← Category.assoc,Powers.analytic_projection,← Functor.map_comp,← Functor.map_comp,
    ← morphism_comp,← morphism_comp,jetMap_proj]

theorem comparison_natural (q : ℕ) :
    (groups J.base q).map (inducedCompletion J f) ≫ comparisonMap h hj hn q =
      comparisonMap h hj hm q ≫ limMap (inducedJets J f q) := by
  apply limit.hom_ext
  rintro ⟨n⟩
  rw [Category.assoc,Category.assoc,comparison_proj,limMap_π,← Category.assoc,comparison_proj]
  change _ = (groups J.base q).map _ ≫ (groups J.base q).map ((inverseMap J f).app (op n))
  rw [← Functor.map_comp,← Functor.map_comp,projections_natural]

theorem equation_283_natural (k : IsCompact J.support) (q : ℕ) :
    (groups J.base q).map (inducedCompletion J f) ≫ (equation_283 h hj hn k q).hom =
      (equation_283 h hj hm k q).hom ≫ limMap (inducedJets J f q) :=
  comparison_natural h hj hm hn f q

end JetCohomology
end ANNS.ChapterIV.SteinLimit
