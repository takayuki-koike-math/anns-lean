module

public import Oka.RestrictionRingStalk

/-! The local ring of the induced reduced subspace is the quotient of the ambient stalk by the ideal of germs vanishing along that subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

theorem ambient (P : Opens E) : ∃ U : Opens Y, cut E U = P := by
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp P.isOpen
  exact ⟨⟨V,hv⟩,SetLike.coe_injective he⟩

theorem kernel_eq (p : E) : RingHom.ker (toStalk D p) = along D E p.val := by
  ext x
  obtain ⟨U,_,hp,s,rfl⟩ := StalkRing.repr x (show p.val ∈ (⊤ : Opens Y) from trivial)
  rw [RingHom.mem_ker,toStalk_germ,along_iff]
  constructor
  · intro h
    obtain ⟨P,t,i,e⟩ := StalkRing.vanishes h
    obtain ⟨V,rfl⟩ := ambient P
    filter_upwards [V.isOpen.mem_nhds (show p.val ∈ V from t)] with y hy _ z
    let w : cut E V := ⟨⟨y,z⟩,hy⟩
    have a := congrArg ((B.induced E).ev w) e
    rw [(B.induced E).res,scalar_eval,map_zero] at a
    exact a
  intro h
  obtain ⟨V,t,o,hv⟩ := mem_nhds_iff.mp h
  let W := U ⊓ (⟨V,o⟩ : Opens Y)
  have j : W ≤ U := inf_le_left
  have w : p ∈ cut E W := ⟨hp,hv⟩
  have e : ρ (B.induced E).R (cut_le E j) (scalar D E U s) = 0 := by
    apply (B.induced E).ext
    intro y
    rw [(B.induced E).res,scalar_eval,map_zero]
    exact t y.property.2 _ y.val.property
  rw [← StalkRing.restrict _ (cut_le E j) w,e,map_zero]

abbrev scalars (D : Thickening S B) (p : E) :=
  let _ := StalkRing.ring D p.val
  stalk S p.val ⧸ along D E p.val

def iso (p : E) :
    let _ := StalkRing.ring D p.val
    (stalk S p.val ⧸ along D E p.val) ≃+* stalk (B.induced E).R p := by
  let _ := StalkRing.ring D p.val
  exact (Ideal.quotEquivOfEq (kernel_eq D p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (onto D p))

theorem iso_mk (p : E) (x : stalk S p.val) :
    let _ := StalkRing.ring D p.val
    iso D p (Ideal.Quotient.mk (along D E p.val) x) = toStalk D p x := by
  let _ := StalkRing.ring D p.val
  dsimp only [iso,RingEquiv.trans_apply]
  rw [Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
end Oka.Grauert.Restriction
