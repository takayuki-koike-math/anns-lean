module

public import ANNS.ChapterIII.ModelTaylor
public import ANNS.ChapterIII.SpaceLocalRings

/-! # ANNS III.2.34. Local and global maps into a model are determined by the coordinate sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

theorem local_ext {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (x : Ω) (φ ψ : LocalRing (model Ω) x →+* B) [IsLocalHom φ] [IsLocalHom ψ]
    (hc : ∀ a, φ (scalar (model Ω) x a) = ψ (scalar (model Ω) x a))
    (hz : ∀ i, φ (globalGerm (model Ω) x (coord Ω i)) =
      ψ (globalGerm (model Ω) x (coord Ω i))) :
    φ = ψ := by
  apply FiniteTaylor.hom_ext φ ψ (parameters x) hc
  intro i
  rw [parameter,map_sub,map_sub,hc,hz]

variable (f g : R ⟶ model Ω)

theorem base_coord (f : R ⟶ model Ω) (p : R.space) (i : Fin n) :
    (show Ω from f.val.base p).val i = R.germValue p (globalGerm R p (pull f (coord Ω i))) :=
  (coord_value (f.val.base p) i).symm.trans (value_pull f p (coord Ω i)).symm

theorem base_eq (p : R.space) (h : ∀ i, globalGerm R p (pull f (coord Ω i)) =
    globalGerm R p (pull g (coord Ω i))) : f.val.base p = g.val.base p := by
  apply Subtype.ext
  funext i
  exact (base_coord f p i).trans
    ((congrArg (R.germValue p) (h i)).trans (base_coord g p i).symm)

theorem stalk_ext (p : R.space) (hn : IsNoetherianRing (LocalRing R p))
    (h : ∀ i, globalGerm R p (pull f (coord Ω i)) =
      globalGerm R p (pull g (coord Ω i))) :
    HEq (f.val.stalkMap p) (g.val.stalkMap p) := by
  suffices eqAt : ∀ (x y : Ω) (_ : x = y)
      (a : (model Ω).space.presheaf.stalk x ⟶ R.space.presheaf.stalk p)
      (b : (model Ω).space.presheaf.stalk y ⟶ R.space.presheaf.stalk p),
      IsLocalHom a.hom → IsLocalHom b.hom →
      (∀ c, a (scalar (model Ω) x c) = b (scalar (model Ω) y c)) →
      (∀ i, a (globalGerm (model Ω) x (coord Ω i)) =
        b (globalGerm (model Ω) y (coord Ω i))) → HEq a b by
    exact eqAt _ _ (base_eq f g p h) _ _ (f.val.prop p) (g.val.prop p)
      (fun c ↦ (local_scalar f p c).trans (local_scalar g p c).symm)
      (fun i ↦ (local_global f p _).trans ((h i).trans (local_global g p _).symm))
  rintro x _ rfl a b ha hb hc hz
  exact heq_of_eq (CommRingCat.hom_ext (local_ext x _ _ hc hz))

theorem morphism_ext (hR : LocallyNoetherian R)
    (h : ∀ i, pull f (coord Ω i) = pull g (coord Ω i)) : f = g := by
  have hg (p : R.space) (i : Fin n) := congrArg (globalGerm R p) (h i)
  exact Subtype.ext (ClosedEmbedding.ext f.val g.val
    (by ext p; exact base_eq f g p (hg p)) (fun p ↦ stalk_ext f g p (hR p) (hg p)))

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
