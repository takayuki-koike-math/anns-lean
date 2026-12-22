module

public import ANNS.ChapterIII.SerreActualTests

/-! # ANNS III.2.132 (v). Testing a bundle current against ∂̄-closed compact forms -/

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

include hp in
theorem currentOnLF_dbar (e : q+(l+1) = n) (S : P.CurrentForm ⊤ p q) :
    currentOnLF B D L (P.currentDbar ⊤ p q S) d k l =
      (-1:ℂ)^(p+q+1) • (currentOnLF B D L S d k (l+1)).comp (D.dCompact k L l) := by
  have e' : q+1+l = n := by rw [Nat.add_assoc,Nat.add_comm 1]; exact e
  apply (toBundleCurrent_bijective B D L d hp e').1
  rw [toBundleCurrent_right,map_smul,← toBundleCurrent_dbar B D L d hp e,toBundleCurrent_right]

/-- The system of closed tests in bidegree (k, l−1) is zero when l is zero. -/
def KillsClosedTests (T : P.CurrentForm ⊤ p (q+1)) (k : ℕ) : ℕ → Prop
  | 0 => True
  | l+1 => ∀ η : D.LF k l L, D.dCompact k L l η = 0 → currentOnLF B D L T d k l η = 0

def CurrentImage (p q k l : ℕ) : Prop :=
  ∀ T : P.CurrentForm ⊤ p (q+1), (∃ S, P.currentDbar ⊤ p q S = T) ↔
    KillsClosedTests B D L d T k l

include hp in
theorem currentImage_iff (e : q+(l+1) = n) :
    CurrentImage B D L d p q k (l+1) ↔ ExactTranspose (D.dCompact k L) l := by
  have e' : q+1+l = n := by rw [Nat.add_assoc,Nat.add_comm 1]; exact e
  let c : ℂ := (-1:ℂ)^(p+q+1)
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h F hF
    let T := toBundleCurrent B D L d hp e' F
    have hv : currentOnLF B D L T d k l = F := toBundleCurrent_left B D L d hp e' _
    obtain ⟨S,hS⟩ := (h T).mpr (by
      intro η hη
      rw [hv]
      exact hF ⟨η,hη⟩)
    refine ⟨c • currentOnLF B D L S d k (l+1),fun η => ?_⟩
    rw [← hS,currentOnLF_dbar B D L d hp e] at hv
    exact DFunLike.congr_fun hv η
  intro h T
  constructor
  · rintro ⟨S,rfl⟩ η hη
    rw [currentOnLF_dbar B D L d hp e,smul_apply,
      ContinuousLinearMap.comp_apply,hη,map_zero,smul_zero]
  intro hT
  obtain ⟨G,hG⟩ := h (currentOnLF B D L T d k l) fun x => hT x.val x.property
  have he : G.comp (D.dCompact k L l) = currentOnLF B D L T d k l :=
    ContinuousLinearMap.ext hG
  refine ⟨c⁻¹ • toBundleCurrent B D L d hp e G,?_⟩
  rw [map_smul,toBundleCurrent_dbar,he,toBundleCurrent_right]
  exact inv_smul_smul₀ hc T

theorem currentImage_top (e : q = n) : CurrentImage B D L d p q k 0 := by
  subst q
  intro T
  exact iff_of_true ⟨0,(above_current d p).elim _ _⟩ trivial

end ANNS.ChapterIII.SupportDuality

