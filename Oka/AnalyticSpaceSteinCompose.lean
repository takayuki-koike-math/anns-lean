module

public import Oka.AnalyticSpaceSteinUniversal
public import Oka.NormalizeFactorProper

/-! Stein projections compose, and the finite ones are exactly the isomorphisms among them. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinProjection
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}

theorem identity (X : AnalyticSpace) : SteinProjection (𝟙 X) where
  proper := isProperMap_id
  structure_iso := (Evaluated.iso_iff _).mpr (fun _ => Function.bijective_id)

theorem comp (h : SteinProjection q) (t : SteinProjection k) :
    SteinProjection (q ≫ k) where
  proper := t.proper.comp h.proper
  structure_iso := (Evaluated.iso_iff _).mpr (fun P =>
    (h.sections (pre k.base P)).comp (t.sections P))

theorem sections_split {r : W ⟶ X} (e : r ≫ q = 𝟙 W) (P : Opens W) :
    Function.Injective (pull q.lift.σ P) := by
  intro a b d
  have i : P ≤ pre r.base (pre q.base P) := fun x hx =>
    show q.base (r.base x) ∈ P by rw [show q.base (r.base x) = x from base_apply e x]; exact hx
  exact (pull_of_eq e.symm P i a).trans
    ((congrArg (fun t => ρ W.R i (pull r.lift.σ (pre q.base P) t)) d).trans
      (pull_of_eq e.symm P i b).symm)

theorem of_iso (e : X ≅ W) : SteinProjection e.hom where
  proper := Normalize.proper_left (k := e.inv.base)
    (congrArg (fun a : X ⟶ X => a.base) e.hom_inv_id) isProperMap_id
  structure_iso := by
    apply (Evaluated.iso_iff _).mpr
    intro P
    refine ⟨sections_split e.inv_hom_id P,?_⟩
    intro s
    let Q := pre e.hom.base P
    have i : P ≤ pre e.inv.base Q := fun x hx =>
      show e.hom.base (e.inv.base x) ∈ P by
        rw [show e.hom.base (e.inv.base x) = x from base_apply e.inv_hom_id x]; exact hx
    refine ⟨ρ W.R i (pull e.inv.lift.σ Q s),?_⟩
    exact (pull_res e.hom.lift.σ i _).symm.trans
      (pull_of_eq e.hom_inv_id.symm Q (pre_le e.hom.base i) s).symm

theorem iso_of_injective (h : SteinProjection q) (i : Function.Injective q.base) :
    IsIso q := by
  obtain ⟨r,d,_⟩ := h.descend (𝟙 X) (fun _ _ e => i e)
  let _ := h.epi
  have k : r ≫ q = 𝟙 W := (cancel_epi q).mp (by rw [← Category.assoc,d,Category.id_comp,
    Category.comp_id])
  exact ⟨r,d,k⟩

theorem iso_of_finite (h : SteinProjection q) (l : ∀ w, (Fiber q.base w).Finite) :
    IsIso q := by
  apply h.iso_of_injective
  intro x y e
  let P := Fiber q.base (q.base y)
  let _ : Finite P := (l _).to_subtype
  let _ : ConnectedSpace P := isConnected_iff_connectedSpace.mp (h.connected _)
  let a : P := ⟨x,e⟩
  let b : P := ⟨y,rfl⟩
  exact congrArg Subtype.val (show a = b from
    isPreconnected_univ.subsingleton (mem_univ a) (mem_univ b))
end SteinProjection
end Oka.Grauert.AnalyticSpace
