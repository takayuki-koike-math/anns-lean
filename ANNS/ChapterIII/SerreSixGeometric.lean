module

public import ANNS.ChapterIII.SerreActualCurrents

/-! # ANNS III.2.132. The six geometric conditions including degree zero and top degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000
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
open Hodge Hodge.DisplayProbe Hodge.DisplayProbe.LaplaceChart FormTopology LocalDolbeault
open Bidegree Bidegree.WithFrame Positivity TensorProduct
open scoped TensorProduct Pointwise
open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction
open Bidegree.Frame
variable [T2Space X] (B : Partners P Q)
    {p q k l n : ℕ} (a b : P.Display)

open MeasureTheory OneOne Bidegree.FiberHodge HodgeVolume Dolbeault
open Bidegree.WithFrame.Connection
variable {d : A.Pure n} (g : Fundamental.Metric d)
open DolbeaultQuotient ANNS.NonnegativeCohomology
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable (C : Cover P) (D : Cover Q) (L : CompactExhaustion X)
variable (hp : p+k = n) (hq : q+l = n)

/-- The compactly supported group of antiholomorphic degree −1 is the zero space. -/
abbrev NegativeDegree := Fin 0 → ℂ

def NextIso (p q k : ℕ) : ℕ → Prop
  | 0 => IsTVSIso (0 : C.topDol p (q+1) →ₗ[ℂ] StrongDual ℂ NegativeDegree)
  | l+1 => IsTVSIso (B.iotaC g C D L p (q+1) k l)

theorem nextIso_top (p k : ℕ) : NextIso B g C D L p n k 0 := by
  have hs := Partners.above_top (b := d) C p
  let e : C.topDol p (n+1) ≃L[ℂ] StrongDual ℂ NegativeDegree := {
    toLinearMap := 0
    invFun _ := 0
    left_inv _ := hs.elim _ _
    right_inv f := by
      apply ContinuousLinearMap.ext
      intro x
      have hx : x = 0 := funext fun i => Fin.elim0 i
      rw [hx,map_zero,map_zero]
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }
  exact ⟨e,rfl⟩

include hp in
theorem six_top :
    List.TFAE [
      IsTVSIso (B.iota g C D L p n k 0),
      NextIso B g C D L p n k 0,
      T2Space (C.topDol p (n+1)),
      T2Space (D.topDolC k 0 L),
      CurrentImage B D L d p n k 0,
      TestImage B D L d p n k 0] := by
  have e := duality_last B g C D L hp
  tfae_have 1 ↔ 2 := iff_of_true e.1 (nextIso_top B g C D L p k)
  tfae_have 1 ↔ 3 := iff_of_true e.1 e.2.1
  tfae_have 1 ↔ 4 := iff_of_true e.1 e.2.2.1
  tfae_have 1 ↔ 5 := iff_of_true e.1 (currentImage_top B D L d rfl)
  tfae_have 1 ↔ 6 := iff_of_true e.1 ((testImage_iff B D L d hp (Nat.add_zero n)).mpr e.2.2.2)
  tfae_finish

include hp hq in
theorem six_geometric :
    List.TFAE [
      IsTVSIso (B.iota g C D L p q k l),
      NextIso B g C D L p q k l,
      T2Space (C.topDol p (q+1)),
      T2Space (D.topDolC k l L),
      CurrentImage B D L d p q k l,
      TestImage B D L d p q k l] := by
  cases l with
  | zero =>
    have h : q = n := hq
    subst q
    exact six_top B g C D L hp
  | succ l =>
    rw [propext (currentImage_iff B D L d hp hq),propext (testImage_iff B D L d hp hq)]
    exact duality_six B g C D L hp hq

end ANNS.ChapterIII.SupportDuality
