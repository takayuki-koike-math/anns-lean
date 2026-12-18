module

public import Oka.AnalyticSpaceOpenSectionPull
public import Oka.AnalyticSpaceOpenFamily

/-! Compatible functions on an open covering family descend uniquely, also over any smaller open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart OpenPart


namespace OpenFamily
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I : Type} {C : I → AnalyticSpace} {u : ∀ i, C i ⟶ T}
variable (a : ∀ i, OpenImmersion (u i)) (d : ∀ x : T, ∃ i, x ∈ Set.range (u i).base)

variable {P : Opens T}

include a d

theorem section_ext {s t : Coeff T.R P}
    (e : ∀ i, pull (u i).lift.σ P s = pull (u i).lift.σ P t) : s = t := by
  apply GermFamily.germ_ext
  rintro ⟨x,hx⟩
  obtain ⟨i,y,rfl⟩ := d x
  apply ((a i).stalk y).injective
  rw [pullAt_germ,pullAt_germ,e]

theorem descend_sections (v : ∀ i, Coeff (C i).R (pre (u i).base P))
    (h : ∀ i j {W : AnalyticSpace} (f : W ⟶ C i) (g : W ⟶ C j),
      f ≫ u i = g ≫ u j → ∀ (x : W) (p : f.base x ∈ pre (u i).base P)
        (q : g.base x ∈ pre (u j).base P),
      f.stalkMap x (germ (C i).R p (v i)) = g.stalkMap x (germ (C j).R q (v j))) :
    ∃! b : Coeff T.R P, ∀ i, pull (u i).lift.σ P b = v i := by
  let D := fun i => P ⊓ (a i).image
  let j := fun i => inclusion (D i)
  choose r t using fun i => ((a i).factor (j i) (fun x => x.property.2)).exists
  have l (i) (x : D i) : (r i).base x ∈ pre (u i).base P := by
    change (r i ≫ u i).base x ∈ P
    rw [t]
    exact x.property.1
  choose b e using fun i => pull_section (D i) (r i) (l i) (v i)
  have w (i) {S : AnalyticSpace} (k : S ⟶ OpenPart.space (D i)) (x : S) :
      (k ≫ j i).stalkMap x (germ T.R (k.base x).property (b i)) =
        (k ≫ r i).stalkMap x (germ (C i).R (l i (k.base x)) (v i)) :=
    (comp_stalk k (j i) x _).trans ((congrArg (k.stalkMap x) (e i _)).trans
      (comp_stalk k (r i) x _).symm)
  have c : TopCat.Presheaf.IsCompatible T.R.obj D b := by
    intro i m
    let Q := D i ⊓ D m
    let g := OpenPart.restrict (inf_le_left : Q ≤ D i)
    let f := OpenPart.restrict (inf_le_right : Q ≤ D m)
    have p : g ≫ j i = inclusion Q := restrict_comp _
    have q : f ≫ j m = inclusion Q := restrict_comp _
    change ρ T.R (inf_le_left : Q ≤ D i) (b i) = ρ T.R inf_le_right (b m)
    apply GermFamily.germ_ext
    intro x
    rw [StalkRing.restrict,StalkRing.restrict]
    apply ((immersion Q).stalk x).injective
    have z : (g ≫ r i) ≫ u i = (f ≫ r m) ≫ u m := by
      rw [Category.assoc,Category.assoc,t,t,p,q]
    exact (Hom.agree p.symm x _ _ _ _).trans ((w i g x).trans
      ((h i m _ _ z x _ _).trans ((w m f x).symm.trans (Hom.agree q x _ _ _ _))))
  obtain ⟨s,k,_⟩ := T.R.existsUnique_gluing' D P (fun _ => homOfLE inf_le_left)
    (fun x hx => Opens.mem_iSup.mpr (by
      obtain ⟨i,hi⟩ := d x
      exact ⟨i,hx,hi⟩)) b c
  have z (i) : pull (u i).lift.σ P s = v i := by
    apply GermFamily.germ_ext
    intro x
    let A := pre (u i).base P
    let m := inclusion A
    let f := OpenPart.lift (D i) (m ≫ u i) (fun y => ⟨y.property,⟨y.val,rfl⟩⟩)
    have p : f ≫ j i = m ≫ u i := lift_comp _ _ _
    have q : f ≫ r i = m := by
      have := (a i).mono
      exact (cancel_mono (u i)).mp (by rw [Category.assoc,t,p])
    have b' : ρ T.R (inf_le_left : D i ≤ P) s = b i := k i
    apply ((immersion A).stalk x).injective
    rw [← pullAt_germ (u i).lift x.val x.property]
    refine (comp_stalk m (u i) x _).symm.trans ((Hom.agree p.symm x P x.property (f.base x).property.1 s).trans ?_)
    refine (congrArg ((f ≫ j i).stalkMap x) ((StalkRing.restrict T.R
      (inf_le_left : D i ≤ P) (f.base x).property s).symm.trans
        (congrArg (germ T.R (f.base x).property) b'))).trans ?_
    exact (w i f x).trans (Hom.agree q x _ _ _ _)
  exact ⟨s,z,fun y hy => section_ext a d fun i => (hy i).trans (z i).symm⟩
end OpenFamily
end Oka.Grauert.AnalyticSpace
