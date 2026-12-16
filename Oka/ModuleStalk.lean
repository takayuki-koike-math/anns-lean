module

public import Oka.CoefficientQuotient
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! Stalks of modules with their linear structure over the global constants. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {M N F : SheafOfModules.{0} B.R}


abbrev K (B : Functions Y) := ↥(constants B ⊤)

def obj (M : SheafOfModules.{0} B.R) (U : Opens Y) : ModuleCat (K B) :=
  letI : Module (K B) (Sec M U) := Module.compHom _
    ((ρ B.R (le_top (a := U))).comp (constants B ⊤).subtype)
  ModuleCat.of (K B) (Sec M U)

def presheaf (M : SheafOfModules.{0} B.R) :
    TopCat.Presheaf (ModuleCat (K B)) (TopCat.of Y) where
  obj U := obj M U.unop
  map {U V} i := ModuleCat.ofHom (X := obj M U.unop) (Y := obj M V.unop)
    { toFun := rst M i.unop.le
      map_add' := fun x y => map_add (M.val.map i).hom x y
      map_smul' := fun a s => by
        change rst M i.unop.le (ρ B.R (le_top (a := U.unop)) a.val • (show Sec M U.unop from s)) =
          ρ B.R (le_top (a := V.unop)) a.val • rst M i.unop.le s
        rw [rst_smul,Transfer.rr] }
  map_id _ := by ext x; exact rst_id M x
  map_comp i j := by ext x; exact (rst_rst M j.unop.le i.unop.le x).symm

abbrev G (M : SheafOfModules.{0} B.R) (p : Y) := ↥((presheaf M).stalk p)

def germ (M : SheafOfModules.{0} B.R) (h : p ∈ U) (s : Sec M U) : G M p :=
  (presheaf M).germ U p h s

theorem repr (x : G M p) (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (s : Sec M V), germ M hv s = x := by
  obtain ⟨V,i,hv,s,hs⟩ := (presheaf M).exists_le_germ_eq x hp
  exact ⟨V,i,hv,s,hs⟩

theorem at_zero (h : p ∈ U) : germ M h 0 = 0 :=
  map_zero ((presheaf M).germ U p h).hom

theorem at_add (h : p ∈ U) (x y : Sec M U) :
    germ M h (x+y) = germ M h x + germ M h y :=
  map_add ((presheaf M).germ U p h).hom x y

theorem at_scale (h : p ∈ U) (z : K B) (x : Sec M U) :
    germ M h (ρ B.R (le_top (a := U)) z.val • x) = z • germ M h x :=
  map_smul ((presheaf M).germ U p h).hom z (show obj M U from x)

theorem at_res (i : V ≤ U) (h : p ∈ V) (x : Sec M U) :
    germ M h (rst _ i x) = germ M (i h) x :=
  (presheaf M).germ_res_apply (homOfLE i) p h x

theorem common {h : p ∈ U} {k : p ∈ V} {x : Sec M U} {y : Sec M V}
    (e : germ M h x = germ M k y) :
    ∃ (W : Opens Y) (_ : p ∈ W) (i : W ≤ U) (j : W ≤ V), rst M i x = rst M j y := by
  obtain ⟨W,hw,i,j,he⟩ := (presheaf M).germ_eq p h k x y e
  exact ⟨W,hw,i.le,j.le,he⟩

theorem vanishes {h : p ∈ U} {x : Sec M U} (e : germ M h x = 0) :
    ∃ (W : Opens Y) (_ : p ∈ W) (i : W ≤ U), rst M i x = 0 := by
  obtain ⟨W,hw,i,j,he⟩ := common (e.trans (at_zero h).symm)
  exact ⟨W,hw,i,he.trans (rst_zero _ _)⟩


def natural (u : M ⟶ N) : presheaf M ⟶ presheaf N where
  app U := ModuleCat.ofHom (X := obj M U.unop) (Y := obj N U.unop)
    { toFun := action u U.unop
      map_add' := map_add (action u U.unop)
      map_smul' := fun a x => map_smul (action u U.unop)
        (ρ B.R (le_top (a := U.unop)) a.val) (show Sec M U.unop from x) }
  naturality := by
    intro V W i
    ext x
    exact action_res u i.unop.le x

def morph (p : Y) (u : M ⟶ N) : G M p →ₗ[K B] G N p :=
  ((TopCat.Presheaf.stalkFunctor (X := TopCat.of Y) (ModuleCat (K B)) p).map (natural u)).hom

theorem morph_germ (u : M ⟶ N) (h : p ∈ U) (x : Sec M U) :
    morph p u (germ M h x) = germ N h (action u U x) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U p h (natural u) x

theorem onto (p : Y) (u : M ⟶ N) [Epi u] : Function.Surjective (morph p u) := by
  intro x
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,y,hy⟩ := epi_lifts u inferInstance _ s p hu
  exact ⟨germ _ hv y,by rw [morph_germ,hy,at_res]⟩

theorem zero_morph {a : M ⟶ N} {b : N ⟶ F} (h : a ≫ b = 0) (x : G M p) :
    morph p b (morph p a x) = 0 := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,morph_germ,action_null h,at_zero]

theorem at_sum [Fintype I] (h : p ∈ U) (x : I → Sec M U) :
    germ M h (∑ j, x j) = ∑ j, germ M h (x j) :=
  map_sum ((presheaf M).germ U p h).hom (fun j => (show obj M U from x j)) _

end Oka.Grauert.AtPoint
