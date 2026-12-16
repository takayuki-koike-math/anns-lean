module

public import ANNS.ChapterII.RingedFraming
public import ANNS.ChapterII.RingedPicard

/-! # II.3.103–104. Čech classes of invertible module sheaves -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}

namespace Framing
variable (c e : Framing M)

def a : A (units X) c.family 1 := fun t ↦
  Additive.ofMul (Frame.trans (c.frame (t 0)) (c.frame (t 1))
    (T := meet c.family t) (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1))

theorem edge_a (i j : c.I) (hi : T ≤ c.family i) (hj : T ≤ c.family j) :
    edge (units X).obj c.family c.a i j hi hj =
      Additive.ofMul (Frame.trans (c.frame i) (c.frame j) hi hj) := by
  unfold edge part a
  apply Frame.trans_res

theorem closed : d (units X) c.family 1 c.a = 0 := by
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext l; fin_cases l <;> rfl⟩
  let Z := meet c.family ![i,j,k]
  have hi : Z ≤ c.family i := fun _ hx ↦ hx 0
  have hj : Z ≤ c.family j := fun _ hx ↦ hx 1
  have hk : Z ≤ c.family k := fun _ hx ↦ hx 2
  have h := delta_one (units X).obj c.family c.a i j k hi hj hk
  unfold part at h
  rw [res_id,edge_a,edge_a,edge_a] at h
  refine h.trans ?_
  have h' : Additive.ofMul (Frame.trans (c.frame i) (c.frame j) hi hj) +
      Additive.ofMul (Frame.trans (c.frame j) (c.frame k) hj hk) =
      Additive.ofMul (Frame.trans (c.frame i) (c.frame k) hi hk) :=
    congrArg Additive.ofMul (Frame.trans_mul _ _ _ _ _ _)
  rw [← h']
  change _ = (0 : Additive (R X Z)ˣ)
  abel

def atlas : Atlas X := ⟨c.I,c.family,c.total,c.a,c.closed⟩

abbrev pair := Atlas.common c.atlas e.atlas

def basisChange : A (units X) (c.pair e) 0 := fun t ↦
  Additive.ofMul (Frame.trans (e.frame (t 0).2) (c.frame (t 0).1)
    (T := meet (c.pair e) t) (fun _ hx ↦ (hx 0).2) (fun _ hx ↦ (hx 0).1))

theorem point_change (i : c.I × e.I) (hi : T ≤ c.pair e i) :
    point (units X).obj (c.pair e) (c.basisChange e) i hi =
      Additive.ofMul (Frame.trans (e.frame i.2) (c.frame i.1)
        (T := T) (hi.trans inf_le_right) (hi.trans inf_le_left)) := by
  unfold point part basisChange
  apply Frame.trans_res

theorem four (a : Frame M U) (b : Frame M V) (p : Frame M W) (q : Frame M D)
    (h : T ≤ U) (k : T ≤ V) (l : T ≤ W) (m : T ≤ D) :
    Additive.ofMul (Frame.trans q b m k) - Additive.ofMul (Frame.trans p a l h) =
      Additive.ofMul (Frame.trans a b h k) - Additive.ofMul (Frame.trans p q l m) := by
  have h₁ := Frame.trans_mul p q b l m k
  have h₂ := Frame.trans_mul p a b l h k
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm, add_comm (Additive.ofMul (Frame.trans a b h k))]
  exact congrArg Additive.ofMul (h₁.trans h₂.symm)

theorem gauge : Atlas.Gauge c.atlas e.atlas := by
  refine ⟨c.basisChange e,?_⟩
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext l; fin_cases l <;> rfl⟩
  let Z := meet (c.pair e) ![i,j]
  have hi : Z ≤ c.pair e i := fun _ hx ↦ hx 0
  have hj : Z ≤ c.pair e j := fun _ hx ↦ hx 1
  have h := delta_zero (units X).obj (c.pair e) (c.basisChange e) i j hi hj
  rw [point_change,point_change] at h
  have h₁ := edge_pull (units X).obj (Atlas.left c.atlas e.atlas) c.a i j hi hj
  have h₂ := edge_pull (units X).obj (Atlas.right c.atlas e.atlas) e.a i j hi hj
  have H₁ := h₁.trans (c.edge_a i.1 j.1 (hi.trans inf_le_left) (hj.trans inf_le_left))
  have H₂ := h₂.trans (e.edge_a i.2 j.2 (hi.trans inf_le_right) (hj.trans inf_le_right))
  unfold edge part at h H₁ H₂
  rw [res_id] at h H₁ H₂
  have hh := four (c.frame i.1) (c.frame j.1) (e.frame i.2) (e.frame j.2)
    (hi.trans inf_le_left) (hj.trans inf_le_left) (hi.trans inf_le_right) (hj.trans inf_le_right)
  exact (h.trans hh).trans (congrArg₂ (fun a b : S (units X).obj Z ↦ a-b) H₁ H₂).symm

theorem independent : c.atlas.cech = e.atlas.cech := (Atlas.gauge_iff _ _).mp (c.gauge e)

end Framing
end Descent
end ANNS.ChapterII.Ringed
