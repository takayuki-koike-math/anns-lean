module

public import Oka.NormalizeConductorResidue

/-! The conductor square as an explicit pullback ring and the universal lifting property. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

namespace Conductor

def compatible : Subring (S × (R ⧸ lower R S)) where
  carrier := {x | Ideal.Quotient.mk _ x.1 = residue R S x.2}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  one_mem' := (map_one _).trans (map_one _).symm
  add_mem' {x y} hx hy :=
    (map_add _ x.1 y.1).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  neg_mem' {x} hx :=
    (map_neg _ x.1).trans ((congrArg Neg.neg hx).trans (map_neg _ _).symm)
  mul_mem' {x y} hx hy :=
    (map_mul _ x.1 y.1).trans ((congrArg₂ (· * ·) hx hy).trans (map_mul _ _ _).symm)

def diagonal : R →+* compatible R S :=
  ((algebraMap R S).prod (Ideal.Quotient.mk _)).codRestrict _ fun r => (residue_mk R S r).symm

theorem diagonal_surjective : Function.Surjective (diagonal R S) := by
  rintro ⟨⟨x,b⟩,h⟩
  obtain ⟨a,ha,hb⟩ := lift_element R S x b h
  exact ⟨a,Subtype.ext (Prod.ext ha hb)⟩

variable (i : Function.Injective (algebraMap R S))
include i

/-- A pullback description permitting zero divisors on either side. -/
def square : R ≃+* compatible R S :=
  RingEquiv.ofBijective (diagonal R S)
    ⟨fun _ _ e => i (congrArg (fun z : compatible R S => z.val.1) e),diagonal_surjective R S⟩

theorem universal {T : Type} [CommRing T] (a : T →+* S) (b : T →+* R ⧸ lower R S)
    (h : (Ideal.Quotient.mk _).comp a = (residue R S).comp b) :
    ∃! c : T →+* R, (algebraMap R S).comp c = a ∧ (Ideal.Quotient.mk _).comp c = b := by
  let f : T →+* compatible R S :=
    (a.prod b).codRestrict _ fun t => DFunLike.congr_fun h t
  let c := (square R S i).symm.toRingHom.comp f
  have e (x : T) : (algebraMap R S (c x),Ideal.Quotient.mk (lower R S) (c x)) = (a x,b x) :=
    congrArg Subtype.val ((square R S i).apply_symm_apply (f x))
  refine ⟨c,⟨RingHom.ext fun x => congrArg Prod.fst (e x),
    RingHom.ext fun x => congrArg Prod.snd (e x)⟩,?_⟩
  intro d hd
  exact RingHom.ext fun x => i ((DFunLike.congr_fun hd.1 x).trans (congrArg Prod.fst (e x)).symm)

end Conductor
end Oka.Grauert.Normalize
