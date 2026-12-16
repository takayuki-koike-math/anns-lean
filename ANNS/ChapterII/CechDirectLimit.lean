module

public import ANNS.ChapterII.CechCoverOrder
public import Mathlib.Algebra.Category.Grp.AB

/-! # ANNS II.3.77. The direct limit and its universal property for arbitrary indexed covers -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

variable (P : X.Presheaf AddCommGrpCat.{u}) (n : ℕ)

abbrev forgetZ : ModuleCat.{u} ℤ ⥤ AddCommGrpCat.{u} := forget₂ _ _
abbrev group (U : ι → Opens X) := forgetZ.obj (H P U n)
abbrev pullH (r : Refinement U V) : group P n U ⟶ group P n V := forgetZ.map (onH P r n)

def Cover.choose {A B : Cover X} (i : A ⟶ B) : Refinement A.family B.family :=
  Classical.choice i.le

def diagram : Cover X ⥤ AddCommGrpCat.{u} where
  obj A := group P n A.family
  map i := pullH P n (Cover.choose i)
  map_id A := by
    unfold pullH
    rw [independent P _ (.refl A.family),onH_id,CategoryTheory.Functor.map_id]
  map_comp i j := by
    unfold pullH
    rw [independent P (Cover.choose (i ≫ j)) ((Cover.choose i).comp (Cover.choose j)),
      onH_comp,CategoryTheory.Functor.map_comp]

abbrev definition_3_77 := colimit (diagram P n)

def leg (h : iSup U = ⊤) : group P n U ⟶ definition_3_77 P n :=
  pullH P n (Cover.fromFamily h) ≫ colimit.ι (diagram P n) (Cover.ofFamily U h)

theorem factor {A : Cover X} (h : iSup U = ⊤) (r : Refinement U A.family) :
    leg P n h = pullH P n r ≫ colimit.ι (diagram P n) A := by
  let i : Cover.ofFamily U h ⟶ A := homOfLE ⟨(Cover.toFamily h).comp r⟩
  unfold leg
  rw [← colimit.w (diagram P n) i,← Category.assoc]
  have e : (diagram P n).map i = pullH P n (Cover.choose i) := rfl
  rw [e,pullH,pullH,← CategoryTheory.Functor.map_comp,← onH_comp,independent P _ r]

theorem leg_refine (h : iSup U = ⊤) (k : iSup V = ⊤) (r : Refinement U V) :
    pullH P n r ≫ leg P n k = leg P n h := by
  rw [factor P n h (r.comp (Cover.fromFamily k)),leg,← Category.assoc]
  simp only [pullH,onH_comp,CategoryTheory.Functor.map_comp]

theorem leg_small (A : Cover X) : leg P n A.total = colimit.ι (diagram P n) A := by
  rw [factor P n A.total (.refl A.family),pullH,onH_id,
    CategoryTheory.Functor.map_id,Category.id_comp]

variable {B : AddCommGrpCat.{u}}
    (d : ∀ {κ : Type u} (V : κ → Opens X), iSup V = ⊤ → (group P n V ⟶ B))
    (hd : ∀ {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
      (h : iSup U = ⊤) (k : iSup V = ⊤) (r : Refinement U V), pullH P n r ≫ d V k = d U h)

include hd in
theorem universal :
    ∃! f : definition_3_77 P n ⟶ B, ∀ {κ : Type u} (V : κ → Opens X) (k : iSup V = ⊤),
      leg P n k ≫ f = d V k := by
  let c : Cocone (diagram P n) :=
    { pt := B
      ι := { app := fun A ↦ d A.family A.total
             naturality := by
               intro A E i
               exact (hd A.total E.total (Cover.choose i)).trans (Category.comp_id _).symm } }
  refine ⟨colimit.desc _ c,?_,?_⟩
  · intro κ V k
    rw [leg,Category.assoc,colimit.ι_desc]
    exact hd k _ (Cover.fromFamily k)
  · intro f hf
    apply colimit.hom_ext
    intro A
    rw [colimit.ι_desc,← leg_small]
    exact hf _ _

end OrderedCech

end ANNS.ChapterII
