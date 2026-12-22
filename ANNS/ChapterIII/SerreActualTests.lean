module

public import ANNS.ChapterIII.SerreDualityMaps

/-! # ANNS III.2.132 (vi). Testing a form against closed bundle currents -/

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
variable [T2Space X] (B : Partners P Q) (D : Cover Q) (L : CompactExhaustion X)
    {p q k l n : ℕ} (a b : P.Display)
open Dolbeault DolbeaultQuotient ANNS.NonnegativeCohomology
variable [SigmaCompactSpace X] (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

include hp hq in
theorem currentOnLF_closed (T : P.CurrentForm ⊤ p q) :
    currentOnLF B D L T d k l ∈ closedDual (D.dCompact k L) (D.sqCompact k L) l ↔
      P.currentDbar ⊤ p q T = 0 := by
  rw [(lfReversal B D L d hp).closed_iff (D.sqCompact k L) hq]
  change P.currentDbar ⊤ p q (toBundleCurrent B D L d hp hq
    (currentOnLF B D L T d k l)) = 0 ↔ _
  rw [toBundleCurrent_right]

include hp hq in
theorem annihilated_by_currents (η : D.LF k l L) :
    (∀ T : P.CurrentForm ⊤ p q, P.currentDbar ⊤ p q T = 0 →
      currentOnLF B D L T d k l η = 0) ↔
    ∀ F : closedDual (D.dCompact k L) (D.sqCompact k L) l, F.val η = 0 := by
  constructor
  · intro h F
    let T := toBundleCurrent B D L d hp hq F.val
    have he : currentOnLF B D L T d k l = F.val := toBundleCurrent_left B D L d hp hq _
    rw [← he]
    exact h T ((currentOnLF_closed B D L d hp hq T).mp (he.symm ▸ F.property))
  intro h T ht
  exact h ⟨_,(currentOnLF_closed B D L d hp hq T).mpr ht⟩

/-- The image in degree zero is zero, in positive degree it is the image of ∂̄. -/
def TestBoundary (k : ℕ) : (l : ℕ) → D.LF k l L → Prop
  | 0, η => η = 0
  | l+1, η => ∃ ξ, D.dCompact k L l ξ = η

omit [SigmaCompactSpace X] in
theorem testBoundary_iff (η : D.LF k l L) :
    TestBoundary D L k l η ↔ ∃ z : cycles (delta (D.dCompact k L)) l,
      z ∈ boundaries (delta (D.dCompact k L)) (square _ (D.sqCompact k L)) l ∧ z.val = η := by
  cases l with
  | zero =>
    constructor
    · intro h
      exact ⟨0,Submodule.zero_mem _,(show η = 0 from h).symm⟩
    rintro ⟨z,h,rfl⟩
    rw [show z = 0 from h]
    rfl
  | succ l =>
    constructor
    · rintro ⟨ξ,rfl⟩
      exact ⟨boundary (delta (D.dCompact k L)) (square _ (D.sqCompact k L)) l ξ,⟨ξ,rfl⟩,rfl⟩
    rintro ⟨_,⟨ξ,rfl⟩,rfl⟩
    exact ⟨ξ,rfl⟩

def TestImage (p q k l : ℕ) : Prop :=
  ∀ η : D.LF k l L, TestBoundary D L k l η ↔
    ∀ T : P.CurrentForm ⊤ p q, P.currentDbar ⊤ p q T = 0 → currentOnLF B D L T d k l η = 0

include hp hq in
theorem testImage_iff :
    TestImage B D L d p q k l ↔ ExactPrimal (D.dCompact k L) (D.sqCompact k L) l := by
  apply forall_congr'
  intro η
  rw [annihilated_by_currents B D L d hp hq,testBoundary_iff]
  exact iff_comm

end ANNS.ChapterIII.SupportDuality

