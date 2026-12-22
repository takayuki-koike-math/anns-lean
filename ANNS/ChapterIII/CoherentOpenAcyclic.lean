module

public import ANNS.ChapterIII.CoherentOpenAdjunction

/-! # II.3.118 on the restriction functor used to prove the coherent Cartan theorem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.TraceOpen

open ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open Oka.Stein.Open Set
variable {X : Type} [TopologicalSpace X] (U : Opens X)

attribute [local instance] has_ext

theorem subsingleton [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (F : AbSheaf (TopCat.of X)) (n : ℕ)
    (h : Subsingleton (((ab U).obj F).H n)) : Subsingleton (Sheaf.H'.{0} F n U) := by
  let e := restrictIso U F
  have a : Subsingleton ((Trace.inv (U : Set X) F).H n) := by
    apply Function.Injective.subsingleton (f := Sheaf.H.map e.hom n)
    apply Function.LeftInverse.injective (g := Sheaf.H.map e.inv n)
    intro v
    refine (Sheaf.H.map_comp_apply e.hom e.inv v).symm.trans ?_
    rw [e.hom_inv_id]
    exact Sheaf.H.map_id_apply _
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ : ParacompactSpace (TopCat.of (U : Set X)) := inferInstanceAs (ParacompactSpace ↥U)
  exact (Along.theta_bijective U F n).1.subsingleton

end ANNS.ChapterIII.SectionTopology.TraceOpen

