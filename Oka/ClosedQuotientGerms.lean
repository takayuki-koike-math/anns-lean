module

public import Oka.ClosedQuotientAmbient

/-! When ideal membership persists locally, vanishing of the residue value equals vanishing of the germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}

/-- A section which belongs to the prescribed ideal at a point belongs at
all nearby points of its domain. -/
def OpenMembership (F : ∀ y : Y, Ideal (stalk S y)) : Prop :=
  ∀ {U : Opens Y} {y : Y} (hy : y ∈ U) (a : Coeff S U), germ S hy a ∈ F y →
    ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, germ S hz a ∈ F z

theorem vanishes_near (h : OpenMembership F) (hp : p ∈ P) (a : Coeff (sheaf D F E) P)
    (ha : eval D F (⟨p,hp⟩ : P) a = 0) :
    ∃ (L : Opens E) (_ : p ∈ L) (i : L ≤ P), ρ (sheaf D F E) i a = 0 := by
  obtain ⟨Q,hq,j,U,i,v,e⟩ := local_ambient D F a hp
  have t := congrArg (eval D F (⟨p,hq⟩ : Q)) e
  rw [eval_res,eval_ambient,ha] at t
  have k := h (i ⟨p,hq⟩) v ((value_zero D F _ _).mp t.symm)
  obtain ⟨V,l,o,hv⟩ := mem_nhds_iff.mp ((continuous_subtypeVal.tendsto p).eventually k)
  let L := (⟨V,o⟩ : Opens E) ⊓ Q
  have r : L ≤ Q := inf_le_right
  refine ⟨L,⟨hv,hq⟩,r.trans j,?_⟩
  rw [← Transfer.rr r j,e,ambient_res,ambient_zero]
  exact fun x => l x.property.1 _

theorem equal_near (h : OpenMembership F) (hp : p ∈ P)
    (a b : Coeff (sheaf D F E) P) (e : eval D F (⟨p,hp⟩ : P) a = eval D F (⟨p,hp⟩ : P) b) :
    ∃ (L : Opens E) (_ : p ∈ L) (i : L ≤ P),
      ρ (sheaf D F E) i a = ρ (sheaf D F E) i b := by
  obtain ⟨L,hl,i,k⟩ := vanishes_near D F h hp (a-b) (by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at k
  exact ⟨L,hl,i,k⟩

theorem residue_repr (p : E) (x : Residue D F p.val) :
    ∃ (P : Opens E) (hp : p ∈ P) (a : Coeff (sheaf D F E) P),
      eval D F (⟨p,hp⟩ : P) a = x := by
  obtain ⟨s,rfl⟩ := mk_surjective D F p.val x
  obtain ⟨U,_,hp,v,rfl⟩ := StalkRing.repr s (show p.val ∈ (⊤ : Opens Y) from trivial)
  let P : Opens E := ⟨Subtype.val ⁻¹' (U : Set Y),U.isOpen.preimage continuous_subtypeVal⟩
  exact ⟨P,hp,fromAmbient D F (fun x : P => x.property) v,rfl⟩
end Oka.Grauert.ClosedQuotient
