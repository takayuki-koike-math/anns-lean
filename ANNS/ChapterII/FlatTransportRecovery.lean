module

public import ANNS.ChapterII.FlatTransportAlong

/-! # ANNS II.3.65, II.3.73, II.3.83. Recovery on intersections and transport in the actual Cousin charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules FlatMaps
open Filter Topology
open scoped ContDiff Manifold

variable {J L R B : Type} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L N B} {f : N → M}

namespace Charts

variable (hf : Continuous f) (P : Along c d f)

def recover : Charts c d f (J × L) where
  V a := ⟨(f ⁻¹' c.U a.1) ∩ d.U a.2,
    ((c.isOpen_U a.1).preimage hf).inter (d.isOpen_U a.2)⟩
  covers y := by
    obtain ⟨i,hi⟩ := c.cover (f y)
    obtain ⟨j,hj⟩ := d.cover y
    exact ⟨(i,j),hi,hj⟩
  source := Prod.fst
  target := Prod.snd
  left _ _ h := h.1
  right _ _ h := h.2
  matrix a := change c d f P.val a.1 a.2
  locally _ _ h := P.parallel _ _ _ h.1 h.2
  compat a b y ha hb := by
    unfold change
    rw [mul_assoc _ (c.transition _ _ _),c.cocycle _ _ _ _ (c.cover _).choose_spec ha.1 hb.1,
      ← mul_assoc (d.transition _ _ _) (_ * _) _,← mul_assoc,
      d.cocycle _ _ _ _ ha.2 hb.2 (d.cover _).choose_spec]

theorem recover_along (hc : c.IsFlat) (hd : d.IsFlat) :
    (recover hf P).along hc hd hf = P :=
  ((recover hf P).unique hc hd hf P (fun _ _ _ ↦ rfl)).symm

theorem local_action {V : Type} [MulAction B V] (T : Charts c d f R)
    (hc : c.IsFlat) (hd : d.IsFlat) (a : R) {y : N} (ha : y ∈ T.V a) (v : V) :
    d.transition (T.target a) (d.cover y).choose y • ((T.along hc hd hf).val y • v) =
    T.matrix a y • (c.transition (T.source a) (c.cover (f y)).choose (f y) • v) := by
  rw [← mul_smul,← mul_smul]
  change (d.transition _ _ _ * T.fiber y) • v = _
  rw [T.fiber_eq a ha,← mul_assoc,← mul_assoc,
    d.cocycle _ _ _ _ (T.right a y ha) (d.cover y).choose_spec (T.right a y ha),
    d.transition_self _ (T.right a y ha),one_mul]

end Charts

end ANNS.ChapterII.LocalDeRham.Change
