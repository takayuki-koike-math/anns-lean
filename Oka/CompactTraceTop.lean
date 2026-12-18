module

public import Oka.CompactTraceLocal

/-! Restriction to the whole trace and the kernel, adapted from ANNS II.3.115 (CompactTraceTop). -/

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

theorem top_le_tr (h : Z ⊆ (V : Set X)) : ⊤ ≤ tr Z V := fun z _ ↦ h z.property

def restrictTop (Z : Set X) (F : AbSheaf X) (V : Opens X) (h : Z ⊆ (V : Set X)) :
    ASec F V →+ ASec (inv Z F) ⊤ :=
  (rr (inv Z F) (top_le_tr h)).comp (onSec Z F V)

theorem restrictTop_res (hu : Z ⊆ (U : Set X)) (hv : Z ⊆ (V : Set X)) (i : U ≤ V)
    (t : ASec F V) : restrictTop Z F U hu (rr F i t) = restrictTop Z F V hv t := by
  unfold restrictTop
  rw [AddMonoidHom.comp_apply,onSec_res,rr_rr]
  rfl

theorem sections_zero (h : Z ⊆ (V : Set X)) (t : ASec F V)
    (ht : restrictTop Z F V h t = 0) :
    ∃ (U : Opens X) (_ : Z ⊆ (U : Set X)) (i : U ≤ V), rr F i t = 0 := by
  have hz : onSec Z F V t = 0 := by
    have e := congrArg (rr (inv Z F) (le_top : tr Z V ≤ ⊤)) ht
    unfold restrictTop at e
    rw [AddMonoidHom.comp_apply,rr_rr,rr_id,map_zero] at e
    exact e
  obtain ⟨U,hu,i,hi⟩ := zero_near_trace t hz
  exact ⟨U,fun x hx ↦ hu (x := ⟨x,hx⟩) (h hx),i,hi⟩
end Oka.Grauert.CompactTrace
