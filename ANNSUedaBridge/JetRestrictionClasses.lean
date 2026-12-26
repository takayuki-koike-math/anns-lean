module

public import ANNSUedaBridge.JetRestrictionAway

/-! # ANNS IV.2.27, IV.2.30. Finite-dimensionality on any Stein family covering the support -/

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
open Oka.Grauert.Serre
variable {κ : Type} {U : ι → Opens R.space}


open ANNS.ChapterIII.SectionTopology
open scoped ANNS.ChapterIII.SectionTopology.Cech

variable {h : IsComplexSpace R} {V : κ → Opens R.space}

theorem restrict_onto (h : IsComplexSpace R) (hm : Coherent M)
    (r : Refinement (X:=R.space.toTopCat) U V) (q : ℕ)
    (s : Surjective (onH ((additive R).obj M).obj r q)) :
    Surjective (CoherentCech.restriction h hm r q) := by
  let _ := CoherentCech.models h hm
  exact (Cech.onto_iff (X:=OkaSpace.analytic h) M r q).mpr s

theorem finite_classes (h : IsComplexSpace R) (hm : Coherent M)
    (c : IsCompact (Oka.Grauert.moduleSupport M)) (q : ℕ)
    (u : Leray ((additive R).obj M) U) :
    let _ := CoherentCech.scalars h hm U q
    FiniteDimensional ℂ (CoherentCech.Classes h hm U q) := by
  let _ := CoherentCech.scalars h hm U q
  let _ := CartanSerre.scalarModule M R.scalar q
  have := CartanSerre.finite_of_support h hm c q
  exact Module.Finite.equiv (CoherentCech.derived h hm u q).symm

theorem finite_restrict (h : IsComplexSpace R) (hm : Coherent M)
    (c : IsCompact (Oka.Grauert.moduleSupport M)) (q : ℕ)
    (u : Leray ((additive R).obj M) U)
    (r : Refinement (X:=R.space.toTopCat) U V)
    (s : Surjective (onH ((additive R).obj M).obj r q)) :
    let _ := CoherentCech.scalars h hm V q
    FiniteDimensional ℂ (CoherentCech.Classes h hm V q) := by
  let _ := CoherentCech.scalars h hm U q
  let _ := CoherentCech.scalars h hm V q
  let _ := CoherentCech.topology h hm U q
  let _ := CoherentCech.topology h hm V q
  have := finite_classes h hm c q u
  exact Module.Finite.of_surjective (CoherentCech.restriction h hm r q).toLinearMap
    (restrict_onto h hm r q s)

theorem finite_panels (hj : J.IsCoherent) (hm : Coherent M)
    (k : IsCompact J.support) (b : Panels h J U) (q n : ℕ) :
    let _ := CoherentCech.scalars h (Powers.quotient_coherent h hj hm n) U q
    FiniteDimensional ℂ
      (CoherentCech.Classes h (Powers.quotient_coherent h hj hm n) U q) := by
  obtain ⟨V,e,a,s⟩ := outside b
  have t := Powers.quotient_coherent h hj hm n
  exact finite_restrict h t (compact_support h hj hm k n) q
    (ambient_leray a s t) (firstPart U V)
    (firstPart_cohomology U V (no_sections h hj hm n e) q)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
