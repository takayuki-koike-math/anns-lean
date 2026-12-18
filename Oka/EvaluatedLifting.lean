module

public import Oka.EvaluatedFinite
public import Oka.PushSections

/-! Factoring a morphism of sheaves of rings through a sectionwise injection by gluing unique lifts. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {D F : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {j : TopCat.of X ⟶ TopCat.of Y}
variable {U W : Opens X} {P Q : Opens Y} {V : Opens Z}

abbrev direct (D : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (j : TopCat.of X ⟶ TopCat.of Y) :=
  ((Opens.map j).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj D

abbrev part (γ : D ⟶ F) (U : Opens X) : Coeff D U →+* Coeff F U :=
  (γ.hom.app (op U)).hom

theorem part_res (γ : D ⟶ F) (i : W ≤ U) (s : Coeff D U) :
    ρ F i (part γ U s) = part γ W (ρ D i s) :=
  congrArg (fun g => g s) (γ.hom.naturality (homOfLE i).op).symm

variable {σ : S ⟶ direct F j} {γ : D ⟶ F}

theorem glue_lifts (hi : ∀ U, Function.Injective (part γ U)) (t : Coeff F U)
    (l : ∀ x : U, ∃ (W : Opens X) (i : W ≤ U), x.val ∈ W ∧
      ∃ a, part γ W a = ρ F i t) : ∃ a, part γ U a = t := by
  choose W i h s e using l
  have c : TopCat.Presheaf.IsCompatible D.obj W s := by
    intro x y
    change ρ D (inf_le_left : W x ⊓ W y ≤ W x) (s x) = ρ D inf_le_right (s y)
    apply hi
    rw [← part_res,← part_res,e,e,rr,rr]
  obtain ⟨a,b,_⟩ := D.existsUnique_gluing' W U (fun x => homOfLE (i x))
    (fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,h ⟨z,hz⟩⟩) s c
  refine ⟨a,?_⟩
  apply local_eq (SheafOfModules.unit F) i (fun z hz => ⟨⟨z,hz⟩,h ⟨z,hz⟩⟩)
  intro x
  change ρ F (i x) (part γ U a) = ρ F (i x) t
  rw [part_res,show ρ D (i x) a = s x from b x,e]

structure Lifts (γ : D ⟶ F) (σ : S ⟶ direct F j) : Prop where
  inj : ∀ U, Function.Injective (part γ U)
  lift : ∀ P (s : Coeff S P), ∃ a, part γ (pre j P) a = pull σ P s

namespace Lifts
variable (l : Lifts γ σ)

def sectionMap (P : Opens Y) : Coeff S P →+* Coeff D (pre j P) where
  toFun s := (l.lift P s).choose
  map_zero' := l.inj _ ((l.lift P 0).choose_spec.trans ((map_zero _).trans (map_zero _).symm))
  map_one' := l.inj _ ((l.lift P 1).choose_spec.trans ((map_one _).trans (map_one _).symm))
  map_add' a b := by
    apply l.inj
    rw [(l.lift P _).choose_spec,map_add,map_add,(l.lift P a).choose_spec,(l.lift P b).choose_spec]
  map_mul' a b := by
    apply l.inj
    rw [(l.lift P _).choose_spec,map_mul,map_mul,(l.lift P a).choose_spec,(l.lift P b).choose_spec]

theorem factor (P : Opens Y) (s : Coeff S P) :
    part γ (pre j P) (l.sectionMap P s) = pull σ P s := (l.lift P s).choose_spec

def arrow : S ⟶ direct D j where
  hom := {
    app P := RingCat.ofHom (l.sectionMap P.unop)
    naturality := by
      intro P Q i
      apply RingCat.hom_ext
      apply RingHom.ext
      intro s
      change l.sectionMap Q.unop (ρ S i.unop.le s) =
        ρ D (pre_le j i.unop.le) (l.sectionMap P.unop s)
      apply l.inj
      rw [← part_res,l.factor,l.factor,pull_res] }

theorem equation (P : Opens Y) (s : Coeff S P) :
    part γ (pre j P) (pull l.arrow P s) = pull σ P s := l.factor P s

theorem bijective (b : Function.Bijective (pull σ P)) :
    Function.Bijective (pull l.arrow P) := by
  constructor
  · intro s t h
    apply b.injective
    rw [← l.equation,← l.equation,h]
  · intro a
    obtain ⟨s,hs⟩ := b.surjective (part γ _ a)
    exact ⟨s,l.inj _ ((l.equation P s).trans hs)⟩
end Lifts
end Oka.Grauert.Evaluated
