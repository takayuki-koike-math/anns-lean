module

public import ANNS.ChapterII.RingedValues
public import ANNS.ChapterII.ComplexFunctionSheaf

/-! # II.3.90 and II.3.97. Local rings of complex-valued function germs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open Filter Topology

/-- Regularity as in II.3.64, with constants, continuity and local inversion. -/
structure Functions (X : TopCat.{0}) extends FunctionRegularity X where
  const : ∀ c x, good (fun _ ↦ c) x
  cont : ∀ {f x}, good f x → ContinuousAt f x
  inv : ∀ {f x}, good f x → f x ≠ 0 → good (fun y ↦ (f y)⁻¹) x

namespace Functions
variable {X : TopCat.{0}} (P : Functions X)

def presheaf : X.Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (P.ring U.unop)
  map i := CommRingCat.ofHom (P.restrict i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : X.Sheaf CommRingCat.{0} :=
  ⟨P.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget CommRingCat) P.presheaf).mpr
    (TopCat.subpresheafToTypes.isSheaf P.represents.sheafify)⟩

def scalar : ℂ →+* P.presheaf.obj (op ⊤) where
  toFun c := P.sectionOf _ (P.const c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def atPoint (x : X) (U : OpenNhds x) :
    P.presheaf.obj (op U.val) ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom {
    toFun := fun f ↦ f.val ⟨x,U.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl }

def eval (x : X) : P.presheaf.stalk x ⟶ CommRingCat.of ℂ := by
  refine colimit.desc ((OpenNhds.inclusion x).op ⋙ P.presheaf)
    ⟨_,⟨fun U ↦ P.atPoint x U.unop,?_⟩⟩
  intro U V i
  rfl

theorem eval_germ (U : Opens X) (x : X) (hx : x ∈ U) (s : P.ring U) :
    P.eval x (P.presheaf.germ U x hx s) = s.val ⟨x,hx⟩ := by
  have e : P.presheaf.germ U x hx ≫ P.eval x = P.atPoint x ⟨U,hx⟩ :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom e s

theorem eval_surjective (x : X) : Function.Surjective (P.eval x) :=
  fun c ↦ ⟨_, P.eval_germ ⊤ x trivial (P.scalar c)⟩

theorem unit_germ {U : Opens X} {x : X} (hx : x ∈ U) (s : P.ring U)
    (hs : s.val ⟨x,hx⟩ ≠ 0) : IsUnit (P.presheaf.germ U x hx s) := by
  obtain ⟨V,hv,i,g,hg⟩ := s.property ⟨x,hx⟩
  have hne : g x ≠ 0 := by rw [(hg ⟨x,hv⟩).2]; exact hs
  obtain ⟨D,hD,ho,hd⟩ := eventually_nhds_iff.mp
    ((P.cont (hg ⟨x,hv⟩).1).eventually_ne hne)
  let W : Opens X := V ⊓ ⟨D,ho⟩
  have hw : x ∈ W := ⟨hv,hd⟩
  let j : W ⟶ U := homOfLE (inf_le_left.trans i.le)
  let t : P.presheaf.obj (op W) :=
    show P.ring W from ⟨fun y ↦ (g y.val)⁻¹, TopCat.PrelocalPredicate.sheafifyOf (P := P.represents) (U := W)
      ⟨fun y ↦ (g y)⁻¹, fun y : W ↦
        ⟨P.inv (hg ⟨y.val,y.property.1⟩).1 (hD _ y.property.2),rfl⟩⟩⟩
  have he : P.presheaf.map j.op s * (t : P.presheaf.obj (op W)) = 1 := by
    apply Subtype.ext
    funext y
    change s.val (j y) * (g y.val)⁻¹ = (1 : ℂ)
    exact (congrArg (· * (g y.val)⁻¹) (hg ⟨y.val,y.property.1⟩).2.symm).trans
      (mul_inv_cancel₀ (hD _ y.property.2))
  refine IsUnit.of_mul_eq_one (P.presheaf.germ W x hw t) ?_
  rw [← P.presheaf.germ_res_apply j x hw s,← map_mul,he,map_one]

theorem local_eval (x : X) : IsLocalHom (P.eval x).hom := by
  constructor
  intro a ha
  obtain ⟨U,hx,s,rfl⟩ := P.presheaf.exists_germ_eq a
  apply P.unit_germ hx s
  exact (P.eval_germ U x hx s) ▸ ha.ne_zero

theorem stalk_local (x : X) : IsLocalRing (P.presheaf.stalk x) :=
  let := P.local_eval x
  RingHom.domain_isLocalRing (P.eval x).hom

theorem unit_iff (x : X) (a : P.presheaf.stalk x) :
    IsUnit a ↔ P.eval x a ≠ 0 := by
  let := P.local_eval x
  exact (isUnit_map_iff (P.eval x).hom a).symm.trans isUnit_iff_ne_zero

end Functions
end ANNS.ChapterII.Ringed
