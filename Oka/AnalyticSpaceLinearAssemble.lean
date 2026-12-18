module

public import Oka.AnalyticSpaceLinearForms
public import Oka.AnalyticSpaceLinearSections

/-! Constructing a linear form from compatible evaluations on sections, and descending them over a prescribed base map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension


namespace LinearSpace
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I : Type} {C : I → AnalyticSpace} {u : ∀ i, C i ⟶ T}
variable (a : ∀ i, OpenImmersion (u i)) (d : ∀ x : T, ∃ i, x ∈ Set.range (u i).base)

variable (g : T ⟶ Y)

def ofSections (b : ∀ U : Opens Y, Sec M U → Coeff T.R (pre g.base U))
    (add : ∀ U (s t : Sec M U), b U (s + t) = b U s + b U t)
    (scale : ∀ U (r : Coeff Y.R U) (s : Sec M U), b U (r • s) = pull g.lift.σ U r * b U s)
    (cut : ∀ {U V : Opens Y} (i : V ≤ U) (s : Sec M U),
      b V (rst M i s) = ρ T.R (pre_le g.base i) (b U s)) : M ⟶ Target g where
  val := {
    app U := ModuleCat.ofHom (X := M.val.obj U) (Y := (Target g).val.obj U)
      { toFun := b U.unop
        map_add' := add U.unop
        map_smul' := scale U.unop }
    naturality := by
      intro P Q i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact cut i.unop.le }

theorem Form.over_eq (w : Form M T) (e : g = w.over) :
    ∃ v : M ⟶ Target g, Form.mk g v = w := by
  subst g
  exact ⟨w.map,rfl⟩

variable (w : ∀ i, M ⟶ Target (u i ≫ g))
variable (e : ∀ i j {S : AnalyticSpace} (f : S ⟶ C i) (k : S ⟶ C j),
  f ≫ u i = k ≫ u j → Form.reindex f ⟨u i ≫ g,w i⟩ = Form.reindex k ⟨u j ≫ g,w j⟩)

include a d e in
theorem descend_value (s : Sec M U) :
    ∃! t : Coeff T.R (pre g.base U), ∀ i, pull (u i).lift.σ _ t =
      component (u i ≫ g).lift (w i) U s := by
  apply OpenFamily.descend_sections a d
  intro i j S f k z x p q
  refine (pullAt_germ f.lift x p _).trans ?_
  exact (Form.germ_eq (e i j f k z) s x p q).trans (pullAt_germ k.lift x q _).symm

include a d e in
theorem assemble :
    ∃ m : M ⟶ Target g, ∀ i, Form.reindex (u i) ⟨g,m⟩ = ⟨u i ≫ g,w i⟩ := by
  choose b v using fun U (s : Sec M U) => (descend_value a d g w e s).exists
  have b' : ∀ U (s t : Sec M U), b U (s+t) = b U s + b U t := by
    intro U s t
    apply OpenFamily.section_ext a d
    intro i
    rw [v,map_add,map_add,v,v]
  have b'' : ∀ U (r : Coeff Y.R U) (s : Sec M U),
      b U (r • s) = pull g.lift.σ U r * b U s := by
    intro U r s
    apply OpenFamily.section_ext a d
    intro i
    rw [v,component_scale,map_mul,v]
    rfl
  have l : ∀ {U V : Opens Y} (j : V ≤ U) (s : Sec M U),
      b V (rst M j s) = ρ T.R (pre_le g.base j) (b U s) := by
    intro U V j s
    apply OpenFamily.section_ext a d
    intro i
    rw [v,component_cut,← pull_res (u i).lift.σ (pre_le g.base j),v]
    rfl
  exact ⟨ofSections g b b' b'' l,fun i =>
    Form.ext rfl fun U s _ => (v U s i).trans (ρ_id _).symm⟩
end LinearSpace
end Oka.Grauert.AnalyticSpace
