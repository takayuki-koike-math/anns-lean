module

public import Oka.NormalizeInterpolation
public import Oka.FibreRank

/-! A bound on the number of branches by the number of local generators of the weak algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {J : Type} [Fintype J] {G : I → X → ℂ}

theorem Frame.bound (s : Frame A G p) (a : Atlas A) (c : J → Branch A)
    (h : ∀ i, (c i).base = p) (k : Function.Injective c) : Fintype.card J ≤ Fintype.card I := by
  apply Fibres.rank_bound (fun t j => (c j).val (G t))
  intro i
  obtain ⟨f,hf,e⟩ := interpolate a c h k (fun j => if j = i then 1 else 0)
  obtain ⟨b,hb⟩ := s.evaluate hf
  exact ⟨b,fun j => (hb (c j) (h j)).symm.trans (e j)⟩

def fibre (A : Functions X) (p : X) : Set (Branch A) := {w | w.base = p}

theorem Frame.finite (h : Frame A G p) (a : Atlas A) : (fibre A p).Finite := by
  by_contra e
  have t : (fibre A p).Infinite := e
  obtain ⟨E,he,hn⟩ := t.exists_subset_card_eq (Fintype.card I + 1)
  have r := h.bound a (fun x : E => x.val) (fun x => he x.property) Subtype.val_injective
  rw [Fintype.card_coe,hn] at r
  omega

theorem finite (a : Atlas A) (p : X) : (fibre A p).Finite := by
  obtain ⟨_,_,_,e⟩ := uniform a p
  exact e.self_of_nhds.finite a

theorem Frame.card (h : Frame A G p) (a : Atlas A) : (fibre A p).ncard ≤ Fintype.card I := by
  let _ := (h.finite a).fintype
  rw [show (fibre A p).ncard = Fintype.card (fibre A p) from Nat.card_eq_fintype_card]
  exact h.bound a (fun x : fibre A p => x.val) (fun x => x.property) Subtype.val_injective
end Oka.Grauert.Normalize
