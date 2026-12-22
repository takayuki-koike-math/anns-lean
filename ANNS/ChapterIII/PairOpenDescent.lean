module

public import ANNS.ChapterIII.PairOpenData

/-! # ANNS III.2.71–72. The two restrictions of a descended morphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
namespace OpenPair

variable {C X Y W : LocallyRingedSpace.{0}}
    (i : C ⟶ X) (j : C ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion i] [LocallyRingedSpace.IsOpenImmersion j]

theorem left_open : LocallyRingedSpace.IsOpenImmersion (left i j) :=
  (pair i j).ι_isOpenImmersion false

theorem right_open : LocallyRingedSpace.IsOpenImmersion (right i j) :=
  (pair i j).ι_isOpenImmersion true

theorem overlap (D : CategoryTheory.GlueData' LocallyRingedSpace.{0}) {a b : D.J} (h : a ≠ b)
    (f : D.U a ⟶ W) (g : D.U b ⟶ W) :
    let G := CategoryTheory.GlueData.ofGlueData' D
    (G.f a b ≫ f = (G.t a b ≫ G.f b a) ≫ g) ↔
      D.f a b h ≫ f = D.t a b h ≫ D.f b a (Ne.symm h) ≫ g := by
  simp only [GlueData.ofGlueData',GlueData'.f',dite_eq_right h,dite_eq_right h.symm,
    Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,cancel_epi]

theorem condition : i ≫ left i j = j ≫ right i j := by
  have h := (pair i j).toGlueData.glue_condition false true
  rw [← Category.assoc] at h
  have e := (overlap (pair' i j) (a := false) (b := true) Bool.false_ne_true
    (left i j) (right i j)).mp h.symm
  change i ≫ left i j = 𝟙 C ≫ j ≫ right i j at e
  rwa [Category.id_comp] at e

def legs (f : X ⟶ W) (g : Y ⟶ W) : ∀ b, piece X Y b ⟶ W
  | false => f
  | true => g

theorem compatible (f : X ⟶ W) (g : Y ⟶ W) (e : i ≫ f = j ≫ g) :
    ∀ a : Bool × Bool, (pair i j).toGlueData.diagram.fst a ≫ legs f g a.1 =
      (pair i j).toGlueData.diagram.snd a ≫ legs f g a.2 := by
  rintro ⟨a,b⟩
  cases a <;> cases b
  · rw [GlueData.diagram_snd,GlueData.t_id,Category.id_comp]
    rfl
  · apply (overlap (pair' i j) (a := false) (b := true) Bool.false_ne_true f g).mpr
    exact e.trans (Category.id_comp _).symm
  · apply (overlap (pair' i j) (a := true) (b := false) (Ne.symm Bool.false_ne_true) g f).mpr
    exact e.symm.trans (Category.id_comp _).symm
  · rw [GlueData.diagram_snd,GlueData.t_id,Category.id_comp]
    rfl

def desc (f : X ⟶ W) (g : Y ⟶ W) (e : i ≫ f = j ≫ g) : space i j ⟶ W :=
  Multicoequalizer.desc (pair i j).toGlueData.diagram W (legs f g) (compatible i j f g e)

theorem left_desc (f : X ⟶ W) (g : Y ⟶ W) (e : i ≫ f = j ≫ g) :
    left i j ≫ desc i j f g e = f :=
  Multicoequalizer.π_desc (pair i j).toGlueData.diagram W (legs f g) (compatible i j f g e) false

theorem right_desc (f : X ⟶ W) (g : Y ⟶ W) (e : i ≫ f = j ≫ g) :
    right i j ≫ desc i j f g e = g :=
  Multicoequalizer.π_desc (pair i j).toGlueData.diagram W (legs f g) (compatible i j f g e) true

theorem ext {f g : space i j ⟶ W} (h : left i j ≫ f = left i j ≫ g)
    (k : right i j ≫ f = right i j ≫ g) : f = g := by
  apply Multicoequalizer.hom_ext (pair i j).toGlueData.diagram
  intro b
  change Bool at b
  cases b
  · exact h
  · exact k

end OpenPair

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
