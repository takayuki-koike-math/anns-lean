module

public import Oka.SplitExtensionPair
public import Oka.ModuleFlasque

/-! The sheaf of split square-zero extensions and the two maps exhibiting the retraction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

def cut (i : V ≤ U) : Pair T M U →+* Pair T M V where
  toFun a := make T M (ρ R i a.fst) (rst M i a.snd)
  map_zero' := Pair.ext (map_zero _) (rst_zero M i)
  map_one' := Pair.ext (map_one _) (rst_zero M i)
  map_add' a b := Pair.ext (map_add _ _ _) (map_add (M.val.map (homOfLE i).op).hom _ _)
  map_mul' a b := by
    refine Pair.ext (map_mul _ _ _) ?_
    change rst M i (a.fst • b.snd + b.fst • a.snd) =
      ρ R i a.fst • rst M i b.snd + ρ R i b.fst • rst M i a.snd
    rw [show ∀ x y : Sec M U, rst M i (x+y) = rst M i x + rst M i y from
      fun x y => map_add (M.val.map (homOfLE i).op).hom x y,rst_smul,rst_smul]

def presheaf : TopCat.Presheaf RingCat (TopCat.of X) where
  obj U := RingCat.of (Pair T M U.unop)
  map i := RingCat.ofHom (cut T M i.unop.le)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    change cut T M le_rfl x = x
    exact Pair.ext (ρ_id _) (rst_id _ _)
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro x
    change cut T M _ x = cut T M j.unop.le (cut T M i.unop.le x)
    exact Pair.ext (rr j.unop.le i.unop.le _).symm (rst_rst _ j.unop.le i.unop.le _).symm

def sheaf : TopCat.Sheaf RingCat (TopCat.of X) :=
  ⟨presheaf T M,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro I V s h
    let b (i : I) : Pair T M (V i) := s i
    obtain ⟨u,hu,h₁⟩ := R.existsUnique_gluing V (fun i => (b i).fst)
      (fun i j => congrArg (fun z : Pair T M (V i ⊓ V j) => z.fst) (h i j))
    obtain ⟨v,hv,h₂⟩ := TopCat.Sheaf.existsUnique_gluing (under M) V (fun i => (b i).snd)
      (fun i j => congrArg (fun z : Pair T M (V i ⊓ V j) => z.snd) (h i j))
    refine ⟨make T M u v,fun i => Pair.ext (hu i) (hv i),?_⟩
    intro t ht
    let c : Pair T M (iSup V) := t
    exact Pair.ext
      (h₁ c.fst (fun i => congrArg (fun z : Pair T M (V i) => z.fst) (ht i)))
      (h₂ c.snd (fun i => congrArg (fun z : Pair T M (V i) => z.snd) (ht i)))⟩

def quotient : sheaf T M ⟶ R := ObjectProperty.homMk {
  app U := RingCat.ofHom (proj T M U.unop)
  naturality := by intro U V i; ext a; rfl }

def inclusion : R ⟶ sheaf T M := ObjectProperty.homMk {
  app U := RingCat.ofHom (incl T M U.unop)
  naturality := by
    intro U V i
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    exact Pair.ext (T := T) rfl (rst_zero M i.unop.le).symm }

theorem retract : inclusion T M ≫ quotient T M = 𝟙 R := by
  ext U a
  rfl
end Oka.Grauert.SplitExtension
