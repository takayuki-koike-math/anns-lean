module

public import ANNSUedaBridge.FormalClosedAdic

/-! # ANNS IV.2.16. Evaluating a countable projective system of modules on an open set -/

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

open ClosedFormal.Adic

abbrev StageSystem (R : LocRingSpC) := ℕᵒᵖ ⥤ Sh R

namespace Sequence
abbrev term (T : StageSystem R) (n : ℕ) := T.obj (op n)
abbrev down (T : StageSystem R) (d : n ≤ m) : term T m ⟶ term T n :=
  T.map (homOfLE d).op
abbrev leg (T : StageSystem R) (n : ℕ) : limit T ⟶ term T n :=
  limit.π T (op n)
abbrev read (T : StageSystem R) (n : ℕ) (s : Coherence.Sec (limit T) U) :
    Coherence.Sec (term T n) U := (leg T n).val.app (op U) s

theorem legs (T : StageSystem R) (d : n ≤ m) :
    leg T m ≫ down T d = leg T n := limit.w T (homOfLE d).op

theorem read_down (T : StageSystem R) (d : n ≤ m) (s : Coherence.Sec (limit T) U) :
    (down T d).val.app (op U) (read T m s) = read T n s :=
  congrArg (fun f : limit T ⟶ term T n => f.val.app (op U) s) (legs T d)

theorem limit_sections (T : StageSystem R) (U : Opens R.space)
    (s : ∀ n, Coherence.Sec (term T n) U)
    (hs : ∀ {i j} (d : i ≤ j), (down T d).val.app (op U) (s j) = s i) :
    ∃! t : Coherence.Sec (limit T) U, ∀ n, read T n t = s n := by
  have a := isLimitOfPreserves (sections R U) (limit.isLimit T)
  obtain ⟨t,b,c⟩ := (Types.isLimit_iff _).mp ⟨a⟩ (fun i => s i.unop)
    (fun d => hs d.unop.le)
  exact ⟨t,fun n => b (op n),fun y e => c y (fun n => e n.unop)⟩

theorem read_ext (T : StageSystem R) {s t : Coherence.Sec (limit T) U}
    (e : ∀ n, read T n s = read T n t) : s = t :=
  (limit_sections T U (fun n => read T n t) (fun d => read_down T d t)).unique e
    (fun _ => rfl)

end Sequence

end FormalModules

end ANNS.ChapterIV.SteinLimit
