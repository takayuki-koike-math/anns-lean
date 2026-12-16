module

public import Oka.ClosedSupportOpens
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! The direct image of abelian sheaves along a closed embedding is fully faithful. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
variable {L N : AbSheaf Y} {U V W : Opens Y} {D P Q : Opens X}
variable (h : Topology.IsClosedEmbedding f)


variable (a : (directAb f).obj F ⟶ (directAb f).obj G)

abbrev atOpen (U : Opens Y) : ASec F (pre f U) →+ ASec G (pre f U) := aa a U

theorem atOpen_res (i : W ≤ U) (x : ASec F (pre f U)) :
    rr G (pre_le f i) (atOpen a U x) = atOpen a W (rr F (pre_le f i) x) := rr_aa a i x

def narrowSec (h : Topology.IsClosedEmbedding f) (D : Opens X) : ASec F D →+ ASec G D :=
  (rr G (pre_wide h D).ge).comp
    ((atOpen a (wide h D)).comp (rr F (pre_wide h D).le))

theorem narrow_res (i : P ≤ D) (x : ASec F D) :
    rr G i (narrowSec a h D x) = narrowSec a h P (rr F i x) := by
  simp only [narrowSec,AddMonoidHom.comp_apply,rr_rr]
  rw [← rr_rr G (pre_wide h P).ge (pre_le f (wide_mono h i)),atOpen_res a (wide_mono h i),rr_rr]

def narrow (h : Topology.IsClosedEmbedding f) : F ⟶ G where
  hom := {
    app V := AddCommGrpCat.ofHom (narrowSec a h V.unop)
    naturality _ _ i := by
      ext x
      exact (narrow_res h a i.unop.le x).symm }

theorem push_narrow : (directAb f).map (narrow a h) = a := by
  ext V x
  change narrowSec a h (pre f V.unop) x = atOpen a V.unop x
  simp only [narrowSec,AddMonoidHom.comp_apply]
  refine (atOpen_res a (le_wide h V.unop) _).trans ?_
  rw [rr_rr,rr_id]

theorem narrow_push (b : F ⟶ G) : narrow ((directAb f).map b) h = b := by
  ext V x
  change rr G (pre_wide h V.unop).ge (aa b _ (rr F (pre_wide h V.unop).le x)) =
    aa b V.unop x
  rw [rr_aa,rr_rr,rr_id]

include h

theorem full : (directAb f).Full where
  map_surjective a := ⟨narrow a h,push_narrow h a⟩

theorem faithful : (directAb f).Faithful where
  map_injective {F G} a b e := by
    rw [← narrow_push h a,e,narrow_push]

end Oka.Grauert.ClosedSupport
