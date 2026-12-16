module

public import Oka.StalkModuleOpen
public import Oka.StalkPowerBound

/-! The linear isomorphism on stalks is semilinear over the change of ring stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open Stein.Open Locality
variable (c) (M) (U : Opens Y) (x : U)


theorem open_constant (z : ℂ) :
    StalkRing.fromOpen S U x (constants (subScalars U c) x z) = constants c x.val z := by
  change StalkRing.fromOpen S U x
    (StalkRing.germ (Open.ring U S) (show x ∈ (⊤ : Opens U) from trivial)
      (ρ S le_top (c z))) = _
  rw [StalkRing.fromOpen_germ,StalkRing.restrict]
  rfl

def openLinear : G (subScalars U c) (Open.restrict U M) x →ₗ[ℂ] G c M x.val where
  toFun := openFun c M U x
  map_add' y z := by
    obtain ⟨L,h,a,s,t,_,rfl,rfl⟩ :=
      two_vectors (0 : stalk (Open.ring U S) x) y z
    rw [← at_add,openFun_germ,openFun_germ,openFun_germ]
    exact at_add c (M := M) ((up_mem U x).mpr h) s t
  map_smul' z y := by
    rw [← constant_action,openFun_act,open_constant,constant_action]
    rfl

def fromOpen : G (subScalars U c) (Open.restrict U M) x ≃ₗ[ℂ] G c M x.val :=
  LinearEquiv.ofBijective (openLinear c M U x) (by
    constructor
    · intro y z
      obtain ⟨L,h,a,s,t,_,rfl,rfl⟩ :=
        two_vectors (0 : stalk (Open.ring U S) x) y z
      change openFun c M U x _ = openFun c M U x _ → _
      rw [openFun_germ,openFun_germ]
      exact (open_iff c M U x).mpr
    · intro y
      obtain ⟨V,_,h,s,rfl⟩ := ComplexStalk.repr y x.property
      refine ⟨ComplexStalk.germ (subScalars U c) (Open.restrict U M)
        (show x ∈ down U V from h) (rst M (Open.cut U V) s),?_⟩
      change openFun c M U x _ = _
      rw [openFun_germ,at_res])

theorem fromOpen_germ {L : Opens U} (h : x ∈ L) (s : Sec M (up U L)) :
    fromOpen c M U x (ComplexStalk.germ (subScalars U c) (Open.restrict U M) h s) =
      ComplexStalk.germ c M ((up_mem U x).mpr h) s :=
  openFun_germ c M U x h s

theorem fromOpen_act (z : stalk (Open.ring U S) x)
    (y : G (subScalars U c) (Open.restrict U M) x) :
    fromOpen c M U x (act z y) = act (StalkRing.fromOpen S U x z) (fromOpen c M U x y) :=
  openFun_act c M U x z y

variable {M}

def ofIso (p : Y) (e : M ≅ N) : G c M p ≃ₗ[ℂ] G c N p where
  toLinearMap := morph c p e.hom
  invFun := morph c p e.inv
  left_inv y := by
    change morph c p e.inv (morph c p e.hom y) = y
    rw [← ComplexStalk.comp,e.hom_inv_id,ComplexStalk.id]
  right_inv y := by
    change morph c p e.hom (morph c p e.inv y) = y
    rw [← ComplexStalk.comp,e.inv_hom_id,ComplexStalk.id]

theorem ofIso_act (p : Y) (e : M ≅ N) (z : stalk S p) (y : G c M p) :
    ofIso c p e (act z y) = act z (ofIso c p e y) :=
  act_natural c p e.hom z y

end Oka.Grauert.StalkModule
