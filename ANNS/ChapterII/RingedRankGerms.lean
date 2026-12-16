module

public import ANNS.ChapterII.RingedRankCharts

/-! # II.3.103. The coordinate map on the stalk -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

open SheafOfModules
namespace LocalCoordinates
variable {I : Type u} [Finite I]


abbrev stalk (M : Modules.Mod X) (x : X) :=
  TopCat.Presheaf.stalk (X := X.carrier) M.val.presheaf x

abbrev germ (M : Modules.Mod X) {x : X} (ht : x ∈ T) :
    sec M T →+ stalk M x :=
  (TopCat.Presheaf.germ (X := X.carrier) M.val.presheaf T x ht).hom

abbrev germR {x : X} (ht : x ∈ T) : R X T →+* X.presheaf.stalk x :=
  (X.presheaf.germ T x ht).hom

noncomputable instance stalk_module (M : Modules.Mod X) (x : X) :
    Module (X.presheaf.stalk x) (stalk M x) :=
  inferInstanceAs (Module (X.presheaf.stalk x)
    (TopCat.Presheaf.stalk (X := X.carrier) (C := AddCommGrpCat.{u})
      (show PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ RingCat.{u}) from M.val).presheaf x))

variable {x : X} (e : Trivialization M U I) (hx : x ∈ U)

theorem germ_res (k : D ≤ T) (a : sec M T) (hd : x ∈ D) :
    germ M hd (resM k a) = germ M (k hd) a :=
  TopCat.Presheaf.germ_res_apply (X := X.carrier) M.val.presheaf (homOfLE k) x hd a

theorem germR_res (k : D ≤ T) (r : R X T) (hd : x ∈ D) :
    germR hd (resR k r) = germR (k hd) r :=
  X.presheaf.germ_res_apply (homOfLE k) x hd r

theorem germ_smul (ht : x ∈ T) (r : R X T) (a : sec M T) :
    germ M ht (r • a) = germR ht r • germ M ht a :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x T ht r a

include hx in
theorem exists_coord (z : stalk M x) : ∃ w : I → X.presheaf.stalk x,
    ∀ {T : Opens X} (h : T ≤ U) (ht : x ∈ T) (a : sec M T), germ M ht a = z →
      ∀ j, w j = germR ht (coords e h a j) := by
  let P : X.carrier.Presheaf AddCommGrpCat.{u} := M.val.presheaf
  obtain ⟨V,k,hv,b,hb⟩ := P.exists_le_germ_eq z hx
  refine ⟨fun j ↦ germR hv (coords e k b j),?_⟩
  intro T m ht a ha j
  obtain ⟨D,hd,i,l,he⟩ := P.germ_eq x hv ht b a (hb.trans ha.symm)
  change resM i.le b = resM l.le a at he
  refine (germR_res i.le (coords e k b j) hd).symm.trans
    (Eq.trans ?_ (germR_res l.le (coords e m a j) hd))
  rw [← coords_res,← coords_res,he]

def vector (hx : x ∈ U) (z : stalk M x) : I → X.presheaf.stalk x :=
  (exists_coord e hx z).choose

theorem vector_germ (h : T ≤ U) (ht : x ∈ T) (a : sec M T) (j : I) :
    vector e hx (germ M ht a) j = germR ht (coords e h a j) :=
  (exists_coord e hx _).choose_spec h ht a rfl j

end LocalCoordinates


end Twist
end Descent
end ANNS.ChapterII.Ringed
