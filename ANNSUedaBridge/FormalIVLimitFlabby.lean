module

public import ANNSUedaBridge.FormalIVLimitKernel
public import ANNSUedaBridge.FormalIVZeroExtension

/-! # ANNS IV.2.16. Flabbiness of the limit of the sheaves of discontinuous germs -/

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

open Sequence

variable (T : StageSystem R)

theorem read_cut (n : ℕ) (i : V ≤ U) (s : Coherence.Sec (limit T) U) :
    read T n (Coherence.cut (limit T) i s) = Coherence.cut (term T n) i (read T n s) :=
  DFunLike.congr_fun (congrArg (fun g => g.hom) ((leg T n).val.naturality (homOfLE i).op)) s

theorem extend_limit (i : V ≤ U) (s : Coherence.Sec (limit (clouds T)) V) :
    ∃ t : Coherence.Sec (limit (clouds T)) U,
      Coherence.cut (limit (clouds T)) i t = s ∧
      ∀ n, read (clouds T) n t = extend (term T n) U (read (clouds T) n s) := by
  let z : ∀ n, Coherence.Sec (term (clouds T) n) U :=
    fun n => extend (term T n) U (read (clouds T) n s)
  have p {k l : ℕ} (d : k ≤ l) :
      (down (clouds T) d).val.app (op U) (z l) = z k :=
    (extend_map (down T d) U (read (clouds T) l s)).trans
      (congrArg (fun a => extend (term T k) U (V := V) a) (read_down (clouds T) d s))
  obtain ⟨t,a,_⟩ := limit_sections (clouds T) U z p
  refine ⟨t,read_ext (clouds T) ?_,a⟩
  intro n
  rw [read_cut,a]
  exact extend_cut (term T n) i (read (clouds T) n s)

theorem flabby_limit : Flabby (limit (clouds T)) := by
  rw [Flabby,SheafModules.isFlabby_iff_restrictions_surjective]
  intro A B i s
  obtain ⟨t,v,_⟩ := extend_limit T i s
  exact ⟨t,v⟩

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
