module

public import ANNSUedaBridge.FormalIVDirectAction
public import ANNSUedaBridge.FormalIVDirectRows
public import ANNSUedaBridge.FormalIVPullMatrix
public import ANNSUedaBridge.FormalTensorDense

/-! # ANNS IV.2.16. Viewing a finite presentation through a closed immersion -/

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

open Division
variable (D : DefiningIdeal R) (E : Sh D.object)

abbrev pushed (D : DefiningIdeal R) (E : Sh D.object) (U : Opens R.space)
    (s : I → Coherence.Sec E (D.pre U)) : I → Coherence.Sec (push D E) U := s

omit [Fintype I] in
theorem direct_vals (p : D.base) (u : p.val ∈ U) (s : I → Coherence.Sec E (D.pre U)) :
    vals (R := D.object) (x := p) (B := D.pre U) u s =
      toLocal D E p ∘ vals (x := p.val) (B := U) u (pushed D E U s) :=
  funext fun i => (toLocal_germ D E p (U := U) u (s i)).symm

theorem direct_spans (a : D.support = univ)
    (s : I → Coherence.Sec E (D.pre U)) (g : Spans E s) :
    Spans (push D E) (pushed D E U s) := by
  apply (spans _).mpr
  intro x u z
  let p : D.base := ⟨x,a.ge (mem_univ x)⟩
  let := pointModule D.object E p
  have t := span_vals (R := D.object) (M := E) (x := p) (B := D.pre U) g u
  rw [direct_vals D E p (U := U)] at t
  have q := Scalar.direct_span (scalarAt D p) (toLocal D E p) (toLocal_smul D E p)
    (D.germRestrict_surjective p) (toLocal_bijective D E p).1 t
  apply (Submodule.mem_span_range_iff_exists_fun _).mp
  exact q.ge Submodule.mem_top

theorem direct_ker (p : D.base) (b : p.val ∈ U)
    (s : I → Coherence.Sec E (D.pre U)) (r : J → I → Division.Fun R U)
    (e : Presents (R := D.object) (M := E) (B := D.pre U) s (pullCols D r)) :
    LinearMap.ker (equation (x := p.val) (B := U) b (pushed D E U s)) =
      Submodule.span (LocalRing R p.val) (Set.range (cols b r)) ⊔
      D.atPoint p.val • (⊤ : Submodule (LocalRing R p.val) (I → LocalRing R p.val)) := by
  let := pointModule D.object E p
  have q := e p b
  rw [equation,direct_vals D E p (U := U),pull_cols] at q
  rw [← D.germRestrict_ker p]
  exact Scalar.direct_relations (scalarAt D p) (toLocal D E p) (toLocal_smul D E p)
    (D.germRestrict_surjective p) (toLocal_bijective D E p).1 q

end FormalModules

end ANNS.ChapterIV.SteinLimit
