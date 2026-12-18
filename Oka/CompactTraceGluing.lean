module

public import Oka.CompactTraceNatural

/-! Lifting sections of the inverse image to ambient sections around a compact subset, by binary gluing. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CompactTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X : Type} [TopologicalSpace X]
variable {Z : Set X} {F G : AbSheaf X} {U V : Opens X} {W : Opens Z} {K L : Set Z}

def Lifts (s : ASec (inv Z F) W) (K : Set Z) :=
  ∃ U : Opens X, K ⊆ tr Z U ∧ CanLift Z F s U

theorem agreement (s : ASec (inv Z F) W)
    (a : tr Z U ≤ W) (b : tr Z V ≤ W) (u : ASec F U) (v : ASec F V)
    (hu : onSec Z F U u = rr (inv Z F) a s)
    (hv : onSec Z F V v = rr (inv Z F) b s) :
    ∃ D : Opens X, tr Z (U ⊓ V) ≤ tr Z D ∧ ∃ i : D ≤ U ⊓ V,
      rr F (i.trans inf_le_left) u = rr F (i.trans inf_le_right) v := by
  have h : onSec Z F (U ⊓ V) (rr F inf_le_left u - rr F inf_le_right v) = 0 := by
    rw [map_sub,onSec_res,onSec_res,hu,hv,rr_rr,rr_rr,sub_self]
  obtain ⟨D,m,i,e⟩ := zero_near_trace _ h
  rw [map_sub,rr_rr,rr_rr,sub_eq_zero] at e
  exact ⟨D,m,i,e⟩

variable [T2Space X]

theorem join (s : ASec (inv Z F) W) (k : IsCompact K) (l : IsCompact L)
    (p : Lifts s K) (q : Lifts s L) : Lifts s (K ∪ L) := by
  obtain ⟨A,hA,a,u,hu⟩ := p
  obtain ⟨B,hB,b,v,hv⟩ := q
  obtain ⟨D,m,r,e⟩ := agreement s a b u v hu hv
  have ka : Subtype.val '' K ⊆ A := image_subset_iff.mpr hA
  have kb : Subtype.val '' L ⊆ B := image_subset_iff.mpr hB
  have kd : Subtype.val '' K ∩ Subtype.val '' L ⊆ D := by
    rintro _ ⟨⟨z,hz,rfl⟩,h⟩
    exact m (x := z) ⟨hA hz,kb h⟩
  obtain ⟨P,Q,hp,hq,i,j,t⟩ := CompactSoft.shrink (k.image continuous_subtypeVal)
    (l.image continuous_subtypeVal) ka kb kd
  have e' := congrArg (rr F t) e
  rw [rr_rr,rr_rr] at e'
  obtain ⟨w,hp',hq'⟩ := glue_two F (rr F i u) (rr F j v) (by rw [rr_rr,rr_rr]; exact e')
  have c : tr Z (P ⊔ Q) ≤ W := sup_le ((tr_mono Z i).trans a) ((tr_mono Z j).trans b)
  refine ⟨P ⊔ Q,union_subset_union (image_subset_iff.mp hp) (image_subset_iff.mp hq),c,w,?_⟩
  refine eq_two (U := tr Z P) (W := tr Z Q) (inv Z F) _ _ ?_ ?_
  · erw [← onSec_res Z F (show P ≤ P ⊔ Q from le_sup_left),hp',onSec_res,hu,rr_rr,rr_rr]
  · erw [← onSec_res Z F (show Q ≤ P ⊔ Q from le_sup_right),hq',onSec_res,hv,rr_rr,rr_rr]

theorem lift (s : ASec (inv Z F) W) (k : IsCompact K) (i : K ⊆ W) : Lifts s K := by
  refine CompactSoft.patches k _ ⟨⊥,empty_subset _,canLift_bot s⟩
    (fun _ _ => join s) ?_
  intro x hx
  obtain ⟨U,hz,t⟩ := local_lift s x (i hx)
  exact ⟨tr Z U,hz,fun _ _ j => ⟨U,j,t⟩⟩
end Oka.Grauert.CompactTrace
