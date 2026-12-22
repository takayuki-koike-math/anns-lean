module

public import ANNSUedaBridge.FormalIVVanishing
public import ANNSUedaBridge.FormalIVDirectAction

/-! # ANNS IV.2.16. Exactness and flabbiness under direct image through a full-support closed embedding -/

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

namespace Vanishing

variable (D : DefiningIdeal R)

theorem push_epi (u : D.support = univ) {E F : Sh D.object} (g : E ⟶ F) [Epi g] :
    Epi ((Modules.direct D.ambient).map g) := by
  apply (TensorStalk.epi_iff (X := R.space.toRingedSpace) _).mpr
  intro y w
  let p : D.base := ⟨y,u.ge (mem_univ y)⟩
  obtain ⟨z,b⟩ := at_surjective (R := D.object) g p (toLocal D F p w)
  obtain ⟨t,rfl⟩ := (toLocal_bijective D E p).2 z
  exact ⟨t,(toLocal_bijective D F p).1 ((toLocal_map D E p g t).trans b)⟩

theorem push_flabby {E : Sh D.object} (v : Flabby E) : Flabby (push D E) := by
  rw [Flabby,SheafModules.isFlabby_iff_restrictions_surjective] at v ⊢
  intro U V i
  exact v (D.pre U) (D.pre V) (fun _ b => i b)

theorem direct_zero : (Modules.direct D.ambient).PreservesZeroMorphisms := by
  unfold Modules.direct
  infer_instance

theorem push_short (u : D.support = univ)
    {S : ShortComplex (Sh D.object)} (e : S.ShortExact) :
    letI := direct_zero D
    (S.map (Modules.direct D.ambient)).ShortExact := by
  let := direct_zero D
  let F := Modules.direct D.ambient
  have : F.IsRightAdjoint := (Modules.proposition_3_99_ii D.ambient).isRightAdjoint
  have m := e.mono_f
  have t := e.epi_g
  exact ShortComplex.ShortExact.mk' (e.exact.map_of_mono_of_preservesKernel F m inferInstance)
    (inferInstanceAs (Mono (F.map S.f))) (push_epi D u S.g)

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
