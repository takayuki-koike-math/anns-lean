module

public import ANNSUedaBridge.JetCohomologyShift

/-! # ANNS IV.2.28. Local acyclicity of the limit and the Leray convention of Chapter II -/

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


open FormalModules.Vanishing Oka.Grauert Oka.Stein
variable {h : IsComplexSpace R} {T : StageSystem R} {U : Opens R.space}

theorem open_shift {S : ShortComplex (Sh R)} (e : S.ShortExact)
    (v : Flabby S.X₂) (l : Surjective (S.g.val.app (op U))) :
    Subsingleton (((Open.ab U).obj (under S.X₁)).H 1) := by
  have k := Open.shortExact U (under_exact e)
  apply first_zero k (Oka.Cartan.flasque_acyclic 0 (Open.flasque U v))
  change Surjective (S.g.val.app (op (Open.up U ⊤)))
  rwa [le_antisymm (Open.up_le U) (Open.up_top U)]

theorem open_higher {S : ShortComplex (Sh R)} (e : S.ShortExact)
    (v : Flabby S.X₂) (n : ℕ) (r : Subsingleton (((Open.ab U).obj (under S.X₃)).H n)) :
    Subsingleton (((Open.ab U).obj (under S.X₁)).H (n+1)) :=
  higher_zero (Open.shortExact U (under_exact e)) n
    (Oka.Cartan.flasque_acyclic n (Open.flasque U v)) r

theorem limit_vanishes (a : LocalConditions h T) (u : good h U) :
    OpenAcyclic (limit T) U := by
  intro n
  induction n generalizing T with
  | zero => exact open_shift (exact_limit a) (flabby_limit T) (compatible_lifts a u)
  | succ n ih => exact open_higher (exact_limit a) (flabby_limit T) (n+1) (ih (descend a))

theorem leray_open {F : AbSheaf R.space.toTopCat} (h : IsComplexSpace R)
    (e : F ≅ (FormalSpace.Completed.additive R).obj M) (v : OpenAcyclic M U) (n : ℕ) (b : 0 < n) :
    Subsingleton (Sheaf.H'.{0} F n U) := by
  let _ := h.hausdorff
  let _ := h.countable
  let _ := ANNS.ChapterIII.ComplexGeometry.remark_2_30 h
  cases n with
  | zero => exact (Nat.lt_irrefl 0 b).elim
  | succ n =>
    apply ANNS.ChapterIII.SectionTopology.TraceOpen.subsingleton U F
    let a := (Open.ab U).mapIso e
    have i : Injective (Sheaf.H.map a.hom (n+1)) := by
      apply Function.LeftInverse.injective (g:=Sheaf.H.map a.inv (n+1))
      intro x
      rw [← Sheaf.H.map_comp_apply,a.hom_inv_id,Sheaf.H.map_id_apply]
    have := v n
    exact i.subsingleton

end JetCohomology
end ANNS.ChapterIV.SteinLimit
