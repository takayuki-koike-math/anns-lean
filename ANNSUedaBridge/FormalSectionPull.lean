module

public import ANNSUedaBridge.FormalIdealRestriction
public import ANNSUedaBridge.FormalGermRing

/-! # ANNS IV.6.15, arbitrary dimension. Holomorphic representatives, their values and their restrictions modulo powers -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open scoped Classical
open RossiTest
namespace FormalPrinciple
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {x : X} {f g : X → ℂ} {U V : Opens X} {Z : Set X} {n : ℕ}

open AlgebraicGeometry
variable {W : Opens X} {T : Opens W} {J : DefiningIdeal L.object}

def fromFunction (h : ∀ x : T,L.Good f x.val.val) : Sec L T :=
  Cartier.Pullback.read (R:=L.object) (T:=surface L W) (LocRingSpC.inclusion L.object W)
    (Z:=T) (U:=domain L f) (fun x hx => h ⟨x,hx⟩) (L.ofGood _ f fun _ d => d)

theorem fromFunction_pt (h : ∀ x : T,L.Good f x.val.val) (y : T) :
    pt L y (fromFunction h) = f y.val.val := by
  let i := LocRingSpC.inclusion L.object W
  let k : T ≤ (Opens.map i.val.base).obj (domain L f) := fun x hx => h ⟨x,hx⟩
  let a := L.ofGood (domain L f) f fun _ d => d
  exact ((surface L W).value_res k (i.val.c.app (op _) a) y).trans
    ((LocRingSpC.remark_3_95 i (V:=domain L f) ⟨y.val,k y.property⟩ a).trans
      (ComplexGeometry.Atlas.value (A:=L) a ⟨y.val.val,h y⟩))

theorem fromFunction_power (h : ∀ x : T,L.Good f x.val.val) (p : T)
    (v : germ L p.val.val f ∈ (J.atPoint p.val.val)^n) (z : J.support = Z) :
    germAt (surface L W) p.property (fromFunction h) ∈
      ((vanishing (surface L W) (Subtype.val ⁻¹' Z)).atPoint p.val)^n := by
  let i := LocRingSpC.inclusion L.object W
  let _ : LocallyRingedSpace.IsOpenImmersion i.val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict L.object.space
      (Opens.isOpenEmbedding (X:=L.object.space.toTopCat) W)
  rw [germ,dite_eq_left (h p)] at v
  exact pull_power (R:=L.object) (T:=surface L W) i (W:=T) (U:=domain L f) p.val p.property (fun x hx => h ⟨x,hx⟩)
    (L.ofGood _ f fun _ d => d) v z

theorem function_power (s : Sec L T) (h : ∀ x : T,L.Good f x.val.val)
    (e : ∀ p : T, pt L p s = f p.val.val) (p : T)
    (v : germ L p.val.val f ∈ (J.atPoint p.val.val)^n) (z : J.support = Z) :
    germAt (surface L W) p.property s ∈
      ((vanishing (surface L W) (Subtype.val ⁻¹' Z)).atPoint p.val)^n := by
  rw [show s = fromFunction h from pt_ext (fun x => (e x).trans (fromFunction_pt h x).symm)]
  exact fromFunction_power h p v z

end FormalPrinciple
end
end ANNS.ChapterIV.JetTopology
