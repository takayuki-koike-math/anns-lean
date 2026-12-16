module

public import ANNS.ChapterII.OpenRankMap
public import ANNS.ChapterII.ModuleGermRule

/-! # ANNS II.3.103. Assemble module morphisms on disjoint open pieces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.OpenRank

open SheafModules.CompactMV.Intrinsic (ambient inc onRing)
open Modules hiding ambient inc
open Descent Descent.Frame RankDescent
universe u
variable {X : RingedSpace.{u}} {W U T D : Opens X}
    {G : (TopCat.of W).Sheaf CommRingCat.{u}}
    {M N : Modules.Mod X} {r s : ℕ}

variable (a : onRing (ring X) W ≅ ring (subspace G))
    {P Q L : Opens W}

theorem onAmbient_map (f : M ⟶ N) (h : T ≤ W) (s : sec M T) :
    onAmbient a ((restrict a).map f) h s = f.val.app (op T) s := by
  obtain ⟨P,rfl⟩ := exists_out h
  rw [onAmbient_image]
  rfl

theorem res_id (s : sec M T) : resM (le_refl T) s = s :=
  ConcreteCategory.congr_hom (M.val.presheaf.map_id (op T)) s

theorem only_section (h : T ≤ ⊥) (z w : sec N T) : z = w :=
  SheafModules.sec_ext (ring X) N (fun _ hx ↦ False.elim (h hx))

variable {ι : Type u} {B : ι → Opens X}
    {H : ∀ i, (TopCat.of (B i)).Sheaf CommRingCat.{u}}
    (e : ∀ i, onRing (ring X) (B i) ≅ ring (subspace (H i)))
    (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)))

abbrev Family (M N : Modules.Mod X) :=
  ∀ i, (restrict (e i)).obj M ⟶ (restrict (e i)).obj N

def splitMap (f : M ⟶ N) : Family e M N := fun i ↦ (restrict (e i)).map f

def glueMap (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j))) (u : Family e M N) :
    LocalMap M N B where
  map i _ h := onAmbient (e i) (u i) h
  natural i _ _ h k := onAmbient_res (e i) (u i) h k
  agree i j T h k s := by
    by_cases h' : i = j
    · subst j
      rfl
    exact only_section ((le_inf h k).trans (disjoint_iff.mp (hd h')).le) _ _

def assemble (hc : iSup B = ⊤) (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (u : Family e M N) : M ⟶ N :=
  (glueMap e hd u).hom hc

theorem assemble_apply (u : Family e M N) (i : ι) (h : T ≤ B i) (s : sec M T) :
    (assemble e hc hd u).val.app (op T) s = onAmbient (e i) (u i) h s := by
  have he := (glueMap e hd u).formula hc s i le_rfl h
  rw [res_id,res_id] at he
  exact he

end ANNS.ChapterII.Ringed.OpenRank
