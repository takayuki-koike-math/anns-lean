module

public import ANNS.ChapterIII.SerreEscapingJets

/-! # ANNS III.2.132. Localizing the global dual on compactly supported currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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
open Dolbeault
variable (d : A.Pure n) (hp : p+k = n) (hq : q+l = n)

theorem globalDual_away (T : StrongDual ℂ (D.Global k l)) (K : Compacts X)
    (h : ∀ v, VanishesOn (D.readForm k l v) K → T v = 0) :
    P.restrictCurrent p q (show Cover.outside K ≤ ⊤ from le_top)
      (fromGlobalDual B D L d hp hq T) = 0 := by
  apply CurrentForm.ext
  intro c hc i
  apply display_current_ext c d hp hq
    ((fromGlobalDual B D L d hp hq T).degree c le_top i)
    ((0 : P.CurrentForm (Cover.outside K) p q).degree c hc i)
  intro η t
  change action c.domain ((fromGlobalDual B D L d hp hq T).val ⟨c,le_top⟩ i) η =
    action c.domain 0 η
  rw [fromGlobalDual_action B D L c d hp hq T i t,map_zero,LinearMap.zero_apply]
  apply h
  intro u x hx hm j
  have hn : x ∉ c.base := fun hcx => hc hcx hm
  exact testInsert_outside D L ⟨B.display c,le_top⟩ i η k l u hx hn j

variable [SigmaCompactSpace X]

theorem fromGlobalDual_compact (T : StrongDual ℂ (D.Global k l)) :
    fromGlobalDual B D L d hp hq T ∈ compactK P d p q := by
  obtain ⟨m,hm⟩ := dual_carrier D L T
  let K : Compacts X := ⟨L m,L.isCompact m⟩
  exact (compactK_iff d _).mpr ⟨K,globalDual_away B D L d hp hq T K hm⟩

def toCompactCurrent :
    StrongDual ℂ (D.Global k l) →ₗ[ℂ] compactK P d p q :=
  (fromGlobalDual B D L d hp hq).codRestrict _ (fromGlobalDual_compact B D L d hp hq)

theorem toCompactCurrent_val (T : StrongDual ℂ (D.Global k l)) :
    (toCompactCurrent B D L d hp hq T).val = fromGlobalDual B D L d hp hq T := rfl

theorem toCompactCurrent_dbar (hq' : q+(l+1) = n) (T : StrongDual ℂ (D.Global k (l+1))) :
    dcK P d p q (toCompactCurrent B D L d hp hq' T) =
      (-1:ℂ)^(p+q+1) • toCompactCurrent B D L d hp (show q+1+l = n by rw [Nat.add_assoc,Nat.add_comm 1]; exact hq')
        (T.comp (D.differential k l)) :=
  Subtype.ext (fromGlobalDual_dbar B D L d hp hq' T)

theorem toCompactCurrent_independent (M : CompactExhaustion X) :
    toCompactCurrent B D L d hp hq = toCompactCurrent B D M d hp hq := by
  apply LinearMap.ext
  intro T
  exact Subtype.ext (fromGlobalDual_independent B D L d hp hq M T)

end ANNS.ChapterIII.SupportDuality


