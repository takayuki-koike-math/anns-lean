module

public import ANNSUedaBridge.FormalIVVanishing
public import ANNSUedaBridge.FormalAdicCartan

/-! # ANNS IV.2.16. From analytic Cartan B to the ambient derived functors on a Stein open -/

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

open Oka.Grauert Oka.Stein

def OpenAcyclic (M : Sh R) (U : Opens R.space) : Prop :=
  ∀ n : ℕ, Subsingleton (((Open.ab U).obj (under M)).H (n+1))

variable {S : ShortComplex (Sh R)}

theorem open_lift (e : S.ShortExact) (a : OpenAcyclic S.X₁ U) :
    Surjective (S.g.val.app (op U)) := by
  have t := Oka.Cartan.lift_of_vanish (Open.shortExact U (under_exact e)) (a 0)
  change Surjective (S.g.val.app (op (Open.up U ⊤))) at t
  rwa [le_antisymm (Open.up_le U) (Open.up_top U)] at t

theorem open_quotient (e : S.ShortExact) (a : OpenAcyclic S.X₁ U)
    (v : Flabby S.X₂) : OpenAcyclic S.X₃ U := by
  intro n
  have h := Open.shortExact U (under_exact e)
  have b : Subsingleton (((Open.ab U).obj (under S.X₂)).H (n+1)) :=
    Oka.Cartan.flasque_acyclic n (Open.flasque U v)
  constructor
  intro t s
  obtain ⟨x,rfl⟩ := Sheaf.H.longSequence_exact₃ h t rfl ((a (n+1)).elim _ _)
  obtain ⟨y,rfl⟩ := Sheaf.H.longSequence_exact₃ h s rfl ((a (n+1)).elim _ _)
  rw [b.elim x y]

theorem of_open (a : OpenAcyclic M U) : AcyclicOn M U := by
  let := additive R U
  refine SheafModules.acyclic_of_cokernels (Γ R U)
    (fun N => OpenAcyclic N U) ?_ a
  intro S e k t
  exact ⟨(ModuleCat.epi_iff_surjective _).mpr (open_lift e k),open_quotient e k (flasque S.X₂)⟩

theorem analytic (h : IsComplexSpace R)
    (u : SteinOpen (ThickModel.functions h) U) (k : Coherent M) : AcyclicOn M U := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  apply of_open
  intro n
  exact Perfect.acyclic (ThickModel.thickening h) ((coherent_iff_oka _).mp k) u
    (n+1) (Nat.succ_pos n)

end Vanishing

end FormalModules

end ANNS.ChapterIV.SteinLimit
