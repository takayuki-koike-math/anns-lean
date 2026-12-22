module

public import ANNSUedaBridge.FormalIVAnalyticSystem
public import ANNSUedaBridge.FormalAdicCartan

/-! # ANNS IV.2.16. Lifting sections through epimorphisms at finite order -/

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
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem Killed.of_epi (k : Killed M n) (f : M ⟶ N) [Epi f] : Killed N n := by
  intro y
  apply part_eq_bot _ (at_surjective f y)
  intro z b
  rw [k y,Submodule.mem_bot] at b
  rw [b,map_zero]

theorem pull_epi (D : DefiningIdeal R) (f : M ⟶ N) [Epi f] :
    Epi ((Modules.inverse D.ambient).map f) := by
  let _ := (Modules.proposition_3_99_ii D.ambient).isLeftAdjoint
  infer_instance

theorem lift_killed {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (l : Coherent N) (v : Killed M n) (f : M ⟶ N) [Epi f] :
    Surjective (f.val.app (op U)) := by
  let D := thick (ideal R) n
  let g : onStage M n ⟶ onStage N n := (Modules.inverse D.ambient).map f
  have eg : Epi g := pull_epi D f
  have b := FormalSpace.OpenTower.lift_sections (R := stage R n) (B := D.pre U)
    (h.finite n) (u n)
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel g) inferInstance eg)
    (ker_coherent g (stage_coherent h k n) (stage_coherent h l n))
  intro t
  obtain ⟨s,e⟩ := b (pulled D t)
  obtain ⟨w,p⟩ := (v.onto U).2 s
  refine ⟨w,((v.of_epi f).onto U).1 ?_⟩
  have a := congrArg (fun z : M ⟶ imageStage N n => z.val.app (op U) w)
    ((Modules.proposition_3_99_ii D.ambient).unit.naturality f)
  refine a.trans ?_
  change g.val.app (op (D.pre U)) ((toStage M n).val.app (op U) w) = _
  rw [p]
  exact e

theorem transition_epi (M : Sh R) (d : n ≤ m) :
    Epi (transition M d) :=
  epi_of_epi_fac (Powers.proj_down (ideal R) M d)

theorem lift_transition {h : IsFormal R} (u : Compact.Simultaneous h U)
    (k : Coherent M) (d : n ≤ m) :
    Surjective ((transition M d).val.app (op U)) := by
  have := transition_epi M d
  exact lift_killed u (level_coherent h k m) (level_coherent h k n)
    (level_killed h k.1 m) (transition M d)

end FormalModules

end ANNS.ChapterIV.SteinLimit
