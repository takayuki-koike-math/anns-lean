module

public import ANNS.ChapterIII.SerrePartnerTransport

/-! # ANNS III.2.132. Distributional coefficients in the dual frame, including empty charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 7900
set_option synthInstance.maxHeartbeats 310000
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set Function
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open scoped Topology Manifold ContDiff Classical CousinData.Vector Bundle
open Atlas Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
variable {P : Presentation A V r}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
open Hodge Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)

omit [T2Space X] in
theorem current_empty (e : ¬ (a.base : Set X).Nonempty)
    (S T : Currents a.domain) : S = T := by
  apply action_ext
  intro φ z
  have t : (φ ⊗ₜ[ℂ] z : Tests a.domain) = 0 :=
    a.test_ext (fun x hx => (e ⟨x,hx⟩).elim)
  rw [t,map_zero,map_zero]

omit [T2Space X] in
theorem current_dim (d : A.Pure n) (e : (a.base : Set X).Nonempty) : a.dim = n := by
  obtain ⟨x,h⟩ := e
  exact (Atlas.dim_eq a.admitted (a.source h)).symm.trans (d x)

omit [T2Space X] in
theorem display_current_ext (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)
    {S T : Currents a.domain}
    (s : S ∈ forms (Current a.domain) a.dim p q)
    (t : T ∈ forms (Current a.domain) a.dim p q)
    (e : ∀ η ∈ forms (Test a.domain) a.dim k l, action a.domain S η = action a.domain T η) :
    S = T := by
  by_cases u : (a.base : Set X).Nonempty
  · exact homogeneous_ext (hp.trans (current_dim a d u).symm)
      (hq.trans (current_dim a d u).symm) s t e
  exact current_empty a u S T

variable (T : StrongDual ℂ (D.LF k l L))

def partnerColumn : DistributionColumn a.domain r :=
  readCurrent D L ⟨B.display a,le_top⟩ T

theorem partnerColumn_action (i : Fin r) {η : Tests a.domain}
    (t : η ∈ forms (Test a.domain) a.dim k l) :
    action a.domain (partnerColumn B D L a T i) η =
      T (partnerInsert B D L a k l i η) :=
  readCurrent_action D L ⟨B.display a,le_top⟩ T i t

theorem partnerColumn_type (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)
    (i : Fin r) :
    partnerColumn B D L a T i ∈ forms (Current a.domain) a.dim p q := by
  by_cases u : (a.base : Set X).Nonempty
  · exact readCurrent_type D L ⟨B.display a,le_top⟩ T i
      (hp.trans (current_dim a d u).symm) (hq.trans (current_dim a d u).symm)
  rw [current_empty a u (partnerColumn B D L a T i) 0]
  exact Submodule.zero_mem _

end ANNS.ChapterIII.SupportDuality

