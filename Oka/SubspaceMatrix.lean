module

public import Oka.SubspaceStalkLift
public import Oka.SubspaceEquations

/-! Restricting a local presentation simply restricts its matrix, with no closedness or coherence requirement on the subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {J : Type} [Fintype I] [Fintype J] {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

abbrev matrixOn (E : Set Y) (t : J → Row S I V) : J → Row (B.induced E).R I (cut E V) :=
  fun l u => scalar D E V (t l u)

theorem equation (E : Set Y) {a : Row S I V} (ha : Equation M s i a) :
    Equation (sheaf D c M E) (columnsOn D c E s) (cut_le E i) (scalar D E V ∘ a) := by
  have e := congrArg (additive D c (M := M) E V) ha
  change restrict D c E (∑ j, a j • rst M i (s j)) = restrict D c E (0 : Sec M V) at e
  simp only [restrict_sum,restrict_smul,restrict_res,restrict_zero] at e
  exact e

theorem matrix_relators (E : Set Y) (hs : Generates M s) (ht : Relators s i t) :
    Relators (columnsOn D c E s) (cut_le E i) (matrixOn D E t) := by
  refine ⟨fun l => equation D c E (ht.1 l),?_⟩
  intro P j a ha p hp
  obtain ⟨z,hz,e⟩ := relation_lift D c hs (j.trans (cut_le E i)) hp a ha
  obtain ⟨d,hd⟩ := decompose c ht (show p.val ∈ V from j hp) z hz
  apply unpack (t := matrixOn D E t) j hp a
  refine ⟨toStalk D p ∘ d,fun u => ?_⟩
  have w := congrArg (toStalk D p) (hd u)
  simp only [rows,Function.comp_apply,map_sum,map_mul,toStalk_germ] at w
  exact w.trans (congrFun e u)
end Oka.Grauert.Restriction
