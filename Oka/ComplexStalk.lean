module

public import Oka.ModuleStalk
public import Oka.PointSupportExact

/-! Stalks over a supplied complex scalar map, including thickenings. This generalizes the construction over the constant subring in ModuleStalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ComplexStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I : Type}
variable (c : ℂ →+* Coeff S ⊤) {M N F : SheafOfModules.{0} S}


def obj (M : SheafOfModules.{0} S) (U : Opens Y) : ModuleCat ℂ :=
  letI : Module ℂ (Sec M U) := Module.compHom _
    ((ρ S (le_top (a := U))).comp c)
  ModuleCat.of ℂ (Sec M U)

def presheaf (M : SheafOfModules.{0} S) :
    TopCat.Presheaf (ModuleCat ℂ) (TopCat.of Y) where
  obj U := obj c M U.unop
  map {U V} i := ModuleCat.ofHom (X := obj c M U.unop) (Y := obj c M V.unop)
    { toFun := rst M i.unop.le
      map_add' := fun x y => map_add (M.val.map i).hom x y
      map_smul' := fun a s => by
        change rst M i.unop.le (ρ S (le_top (a := U.unop)) (c a) • (show Sec M U.unop from s)) =
          ρ S (le_top (a := V.unop)) (c a) • rst M i.unop.le s
        rw [rst_smul,Transfer.rr] }
  map_id _ := by ext x; exact rst_id M x
  map_comp i j := by ext x; exact (rst_rst M j.unop.le i.unop.le x).symm

abbrev G (M : SheafOfModules.{0} S) (p : Y) := ↥((presheaf c M).stalk p)

def germ (M : SheafOfModules.{0} S) (h : p ∈ U) (s : Sec M U) : G c M p :=
  (presheaf c M).germ U p h s

variable {c} in
theorem repr (x : G c M p) (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (s : Sec M V), germ c M hv s = x := by
  obtain ⟨V,i,hv,s,hs⟩ := (presheaf c M).exists_le_germ_eq x hp
  exact ⟨V,i,hv,s,hs⟩

theorem at_zero (h : p ∈ U) : germ c M h 0 = 0 :=
  map_zero ((presheaf c M).germ U p h).hom

theorem at_add (h : p ∈ U) (x y : Sec M U) :
    germ c M h (x+y) = germ c M h x + germ c M h y :=
  map_add ((presheaf c M).germ U p h).hom x y

theorem at_scale (h : p ∈ U) (z : ℂ) (x : Sec M U) :
    germ c M h (ρ S (le_top (a := U)) (c z) • x) = z • germ c M h x :=
  map_smul ((presheaf c M).germ U p h).hom z (show obj c M U from x)

theorem at_res (i : V ≤ U) (h : p ∈ V) (x : Sec M U) :
    germ c M h (rst _ i x) = germ c M (i h) x :=
  (presheaf c M).germ_res_apply (homOfLE i) p h x

variable {c} in
theorem common {h : p ∈ U} {k : p ∈ V} {x : Sec M U} {y : Sec M V}
    (e : germ c M h x = germ c M k y) :
    ∃ (W : Opens Y) (_ : p ∈ W) (i : W ≤ U) (j : W ≤ V), rst M i x = rst M j y := by
  obtain ⟨W,hw,i,j,he⟩ := (presheaf c M).germ_eq p h k x y e
  exact ⟨W,hw,i.le,j.le,he⟩

variable {c} in
theorem vanishes {h : p ∈ U} {x : Sec M U} (e : germ c M h x = 0) :
    ∃ (W : Opens Y) (_ : p ∈ W) (i : W ≤ U), rst M i x = 0 := by
  obtain ⟨W,hw,i,j,he⟩ := common (e.trans (at_zero c h).symm)
  exact ⟨W,hw,i,he.trans (rst_zero _ _)⟩


def natural (u : M ⟶ N) : presheaf c M ⟶ presheaf c N where
  app U := ModuleCat.ofHom (X := obj c M U.unop) (Y := obj c N U.unop)
    { toFun := action u U.unop
      map_add' := map_add (action u U.unop)
      map_smul' := fun a x => map_smul (action u U.unop)
        (ρ S (le_top (a := U.unop)) (c a)) (show Sec M U.unop from x) }
  naturality := by
    intro V W i
    ext x
    exact action_res u i.unop.le x

def morph (p : Y) (u : M ⟶ N) : G c M p →ₗ[ℂ] G c N p :=
  ((TopCat.Presheaf.stalkFunctor (X := TopCat.of Y) (ModuleCat ℂ) p).map (natural c u)).hom

theorem morph_germ (u : M ⟶ N) (h : p ∈ U) (x : Sec M U) :
    morph c p u (germ c M h x) = germ c N h (action u U x) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U p h (natural c u) x

theorem onto (p : Y) (u : M ⟶ N) [Epi u] : Function.Surjective (morph c p u) := by
  intro x
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,y,hy⟩ := epi_lifts u inferInstance _ s p hu
  exact ⟨germ c _ hv y,by rw [morph_germ,hy,at_res]⟩

theorem zero_morph {a : M ⟶ N} {b : N ⟶ F} (h : a ≫ b = 0) (x : G c M p) :
    morph c p b (morph c p a x) = 0 := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,morph_germ,action_null h,at_zero]

theorem at_sum [Fintype I] (h : p ∈ U) (x : I → Sec M U) :
    germ c M h (∑ j, x j) = ∑ j, germ c M h (x j) :=
  map_sum ((presheaf c M).germ U p h).hom (fun j => (show obj c M U from x j)) _

end Oka.Grauert.ComplexStalk
