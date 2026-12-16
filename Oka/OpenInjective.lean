module

public import Oka.OpenPresheaf

/-! Injectives restrict to injectives on open subspaces. Extend a test monomorphism by zero and use the sheafification adjunction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open AnalyticSheaf Transfer Stein SiteSections
open Stein.Open
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {U V W T : Opens Y}
variable {F H : SheafOfModules.{0} R} {M N : SheafOfModules.{0} (ring U R)} {S P : Opens U}


abbrev view (F : SheafOfModules.{0} R) :=
  (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj F.val

def outside (a : M ⟶ restrict U F) (V : Opens Y) : Ext M V →ₗ[Coeff R V] Sec F V where
  toFun x := if h : V ≤ U then rst F (down_le U h) (action a (down U V) x.val) else 0
  map_add' x y := by
    split
    · rw [show (x+y).val = (x.val : Sec M (down U V)) + y.val from rfl,map_add,Thickening.rst_add]
    · simp
  map_smul' r x := by
    split
    · change rst F _ (action a _ ((ρ R (Open.cut U V) r : Coeff (ring U R) (down U V)) •
        (x.val : Sec M (down U V)))) = r • _
      rw [map_smul]
      change rst F _ (ρ R _ _ • (show Sec F _ from action a _ x.val)) = _
      rw [rst_smul,Transfer.rr,ρ_id]
    · exact (smul_zero _).symm

theorem outside_eq (a : M ⟶ restrict U F) (h : V ≤ U) (x : Ext M V) :
    outside a V x = rst F (down_le U h) (action a (down U V) x.val) := dite_eq_left h

def extend (a : M ⟶ restrict U F) : preExt M ⟶ view F where
  app V := ModuleCat.ofHom (outside a V.unop)
  naturality := by
    intro V W i
    ext x
    let j := i.unop.le
    change outside a W.unop (restrictExt M j x) = rst F j (outside a V.unop x)
    by_cases h : V.unop ≤ U
    · rw [outside_eq a (j.trans h),outside_eq a h,rst_rst]
      have ht : action a _ (restrictExt M j x).val =
          rst F (up_mono U (down_mono U j)) (action a _ x.val) :=
        action_res a (down_mono U j) _
      rw [ht,rst_rst]
    · have e : x = (0 : Ext M V.unop) := Subtype.ext (x.property h)
      rw [e,map_zero,map_zero,map_zero,rst_zero]

def inside (S : Opens U) (M : SheafOfModules.{0} (ring U R)) :
    Sec M S →ₗ[Coeff (ring U R) S] Ext M (up U S) where
  toFun x := ⟨rst M (lift U (le_refl (up U S))) x,fun h => (h (up_le U)).elim⟩
  map_add' x y := Subtype.ext (Thickening.rst_add M _ x y)
  map_smul' r x := Subtype.ext (rst_smul M _ r x)

theorem inside_res (M : SheafOfModules.{0} (ring U R)) (i : S ≤ P) (x : Sec M P) :
    inside S M (rst M i x) = restrictExt M (up_mono U i) (inside P M x) := by
  apply Subtype.ext
  exact (rst_rst M (lift U (le_refl _)) i x).trans
    (rst_rst M (down_mono U (up_mono U i)) (lift U (le_refl _)) x).symm

def back (b : preExt M ⟶ view F) : M ⟶ restrict U F where
  val := {
    app V := ModuleCat.ofHom (X := Sec M V.unop) (Y := Sec (restrict U F) V.unop)
      { toFun := fun x => b.app (op (up U V.unop)) (inside V.unop M x)
        map_add' := fun x y => by rw [map_add]; exact map_add _ _ _
        map_smul' := fun r x => by rw [map_smul]; exact map_smul (b.app (op (up U V.unop))).hom (show Coeff R _ from r) (inside V.unop M x) }
    naturality := by
      intro V W i
      ext x
      let k := up_mono U i.unop.le
      have he := congrArg (fun h => h.hom (inside V.unop M x))
        (b.naturality (homOfLE k).op)
      change b.app _ (inside W.unop M (rst M i.unop.le x)) = _
      rw [inside_res]
      exact he }


theorem back_extend (a : M ⟶ restrict U F) : back (extend a) = a := by
  ext S x
  let i := lift U (le_refl (up U S.unop))
  change outside a _ (inside S.unop M x) = action a _ x
  rw [outside_eq a (up_le U)]
  have e : action a (down U (up U S.unop)) (inside S.unop M x).val = rst F (up_mono U i) (action a _ x) :=
    action_res a i x
  rw [e,rst_rst,rst_id]

theorem back_comp (a : M ⟶ N) (b : preExt N ⟶ view F) :
    back (extMap a ≫ b) = a ≫ back b := by
  ext S x
  have e : (extMap a).app (op (up U S.unop)) (inside S.unop M x) =
      inside S.unop N (action a S.unop x) := Subtype.ext (action_res a _ _)
  exact congrArg (fun y => b.app (op (up U S.unop)) y) e

theorem on_open (U : Opens Y) (F : SheafOfModules.{0} R) [Injective F] :
    Injective (restrict U F) := by
  constructor
  intro M N a i hi
  let α := 𝟙 R.obj
  let L := PresheafOfModules.sheafification (R := R) α
  let adj := PresheafOfModules.sheafificationAdjunction (R := R) α
  let f := (adj.homEquiv _ F).symm (extend a)
  have h : Mono (extMap i) := mono_ext i
  have hm : Mono (L.map (extMap i)) := inferInstance
  let b := Injective.factorThru f (L.map (extMap i))
  refine ⟨back (adj.homEquiv _ F b),?_⟩
  have ht := adj.homEquiv_naturality_left (extMap i) b
  rw [show L.map (extMap i) ≫ b = f from Injective.comp_factorThru f _,
    show adj.homEquiv _ F f = extend a from (adj.homEquiv _ F).apply_symm_apply _] at ht
  rw [← back_comp,← ht,back_extend]

end Oka.Grauert.Locality
