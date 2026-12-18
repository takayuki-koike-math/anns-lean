module

public import Oka.RestrictionSections

/-! Reduced restriction to a subset as a sheaf of modules over the induced analytic structure sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (M)

abbrev Space (P : Opens E) :=
  let _ := actionOn D c M P
  ↥(sections D c M P)

def obj (P : Opens E) : ModuleCat ((B.induced E).R.obj.obj (op P)) :=
  let _ := actionOn D c M P
  ModuleCat.of (Coeff (B.induced E).R P) (sections D c M P)

def res (i : Q ≤ P) (s : Space D c M P) : Space D c M Q :=
  ⟨fun y => s.val ⟨y.val,i y.property⟩,
    (localSection D c M E).sheafify.res (homOfLE i) s.val s.property⟩

theorem res_smul (i : Q ≤ P) (r : Coeff (B.induced E).R P) (s : Space D c M P) :
    let _ := actionOn D c M P
    let _ := actionOn D c M Q
    res D c M i (r • s) = ρ (B.induced E).R i r • res D c M i s := by
  let _ := actionOn D c M P
  let _ := actionOn D c M Q
  apply Subtype.ext
  funext x
  change coefficient D (⟨x.val,i x.property⟩ : P) r • s.val ⟨x.val,i x.property⟩ =
    coefficient D x (ρ (B.induced E).R i r) • s.val ⟨x.val,i x.property⟩
  rw [coefficient_res]

def presheaf (E : Set Y) : PresheafOfModules (B.induced E).R.obj where
  obj P := obj D c M P.unop
  map {P Q} i := ModuleCat.ofHom (X := obj D c M P.unop)
    (Y := (ModuleCat.restrictScalars (((B.induced E).R.obj).map i).hom).obj (obj D c M Q.unop))
    { toFun := res D c M i.unop.le
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => res_smul D c M i.unop.le r t }
  map_id _ := by ext s; rfl
  map_comp _ _ := by ext s; rfl

def sheaf (E : Set Y) : SheafOfModules.{0} (B.induced E).R where
  val := presheaf D c M E
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (X := TopCat.of E) (presheaf D c M E).presheaf).mpr
    exact (TopCat.subsheafToTypes (localSection D c M E).sheafify).property
end Oka.Grauert.Restriction
