module

public import Oka.RestrictionDescend

/-! A locally representable family of elements of module stalks is induced by a unique section, over arbitrary coefficients. -/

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

theorem germ_ext {s t : Sec M U}
    (h : ∀ y : U, ComplexStalk.germ c M y.property s = ComplexStalk.germ c M y.property t) :
    s = t := by
  choose W w i j e using fun y : U => ComplexStalk.common (h y)
  exact local_eq M i (fun y hy => ⟨⟨y,hy⟩,w ⟨y,hy⟩⟩) s t e

theorem glue (x : ∀ y : U, ComplexStalk.G c M y.val)
    (h : ∀ y : U, ∃ (V : Opens Y) (i : V ≤ U), y.val ∈ V ∧ ∃ s : Sec M V,
      ∀ z : V, ComplexStalk.germ c M z.property s = x ⟨z.val,i z.property⟩) :
    ∃! s : Sec M U, ∀ y : U, ComplexStalk.germ c M y.property s = x y := by
  choose V i k s e using h
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) := (SheafOfModules.toSheaf S).obj M
  have comp : TopCat.Presheaf.IsCompatible F.obj V s := by
    intro y z
    change rst M (inf_le_left : V y ⊓ V z ≤ V y) (s y) = rst M inf_le_right (s z)
    apply germ_ext c
    intro t
    rw [ComplexStalk.at_res,ComplexStalk.at_res]
    exact (e y ⟨t.val,t.property.1⟩).trans (e z ⟨t.val,t.property.2⟩).symm
  obtain ⟨t,ht,_⟩ := F.existsUnique_gluing' V U (fun y => homOfLE (i y))
    (fun a ha => Opens.mem_iSup.mpr ⟨⟨a,ha⟩,k ⟨a,ha⟩⟩) s comp
  have et (y : U) : ComplexStalk.germ c M y.property t = x y := by
    rw [← ComplexStalk.at_res c (i y) (k y),show rst M (i y) t = s y from ht y]
    exact e y ⟨y.val,k y⟩
  exact ⟨t,et,fun b hb => germ_ext c fun y => (hb y).trans (et y).symm⟩
end Oka.Grauert.Restriction
