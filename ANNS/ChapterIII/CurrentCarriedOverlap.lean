module

public import ANNS.ChapterIII.CurrentCarriedTest

/-! # ANNS III.2.146. Compatibility of the local current actions on the overlap -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]
    {P : Presentation A V r} (a b : P.Display)

open Hodge
open AnalyticGeometry.Integration.Restriction
open scoped Manifold
variable {K J : Set X} {α : P.BaseForm ⊤}

theorem cut_point (U : Opens X) (α : P.BaseForm ⊤) {z : H a.dim}
    (hz : z ∈ (a.cut U).domain) :
    evaluate (a.cut U).domain z (read (a.cut U) α) = evaluate a.domain z (read a α) := by
  have h := a.from_domain (a.cut_domain_le U hz)
  have he := a.coords_self h
  rw [a.e.right_inv hz.1] at he
  unfold read
  rw [α.change (a.cut U) a le_top le_top (a.cut_le U)]
  refine (((a.cut U).substitution a (a.cut_le U)).pullForm_apply (read a α) hz).trans ?_
  change back (Jacobian.hol (a.coords a) z) (evaluate a.domain (a.e (a.e.symm z)) _) = _
  rw [he,back_one,a.e.right_inv hz.1]

theorem transport_test (e : a.base ≤ b.base) (ha : Carried α K) (hk : IsCompact K)
    (hs : K ⊆ a.base) :
    includeForm b.domain (push (b.cut_domain_le a.base)
      (pullTest (a.overlap b e).symm (retractTest a.domain (read a α)))) = read b α := by
  let η := pullTest (a.overlap b e).symm (retractTest a.domain (read a α))
  have he : includeForm (b.cut a.base).domain η = read (b.cut a.base) α := by
    unfold η
    rw [include_pullTest,carried_test a ha hk hs]
    exact (α.change (b.cut a.base) a le_top le_top (b.cut_in a.base)).symm
  apply evaluate_ext
  intro z hz
  rw [Frame.include_ev,ev_push]
  by_cases hy : z ∈ (b.cut a.base).domain
  · change Frame.ev z η = _
    exact (Frame.include_ev η z).symm.trans ((congrArg (evaluate (b.cut a.base).domain z) he).trans
      (cut_point b _ α hy))
  change Frame.ev z η = _
  rw [Frame.ev_zero η hy]
  exact (ha ⟨b,le_top⟩ z hz (fun h => hy ⟨hz.1,hz.2,hs h⟩)).symm

theorem act_restrict (T : Forms P k) (e : a.base ≤ b.base)
    (ha : Carried α K) (hk : IsCompact K) (hs : K ⊆ a.base) :
    localAction T a (read a α) = localAction T b (read b α) := by
  unfold localAction
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← T.property.1 a b e,
    Display.pullDistribution,LinearMap.comp_apply,transport_action,restrict_action]
  exact congrArg (action b.domain (T.val b)) ((retract_eq _).symm.trans
    (congrArg (retractTest b.domain) (transport_test a b e ha hk hs)))

theorem act_change (T : Forms P k) (ha : Carried α K) (hk : IsCompact K)
    (hs : K ⊆ a.base) (ht : K ⊆ b.base) :
    localAction T a (read a α) = localAction T b (read b α) := by
  have i : K ⊆ (a.cut b.base).base := fun _ h => ⟨hs h,ht h⟩
  exact (act_restrict _ _ T (a.cut_le _) ha hk i).symm.trans
    (act_restrict _ _ T (a.cut_in _) ha hk i)

end ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing