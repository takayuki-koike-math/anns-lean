module

public import Oka.FormalComparisonStalk
public import Oka.FormalLiftsKrull
public import Oka.StalkGenerationOpen
public import Oka.ExceptionalSections

/-! The subsheaf defined by a family of linear conditions on stalks. The powers of the maximal ideals used in the conditions may depend on the point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]

abbrev Part (M : SheafOfModules.{0} S) (p : Y) :=
  let _ := structureAt c M p
  Submodule (stalk S p) (G c M p)

abbrev power (M : SheafOfModules.{0} S) (p : Y) (n : ℕ) : Part c M p :=
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  maximal D p ^ n • (⊤ : Submodule (stalk S p) (G c M p))

variable (P : ∀ y, Part c M y)

def Bounded : Prop := ∀ y, ∃ n : ℕ, power D c M y n ≤ P y

def condition : M.Submodule where
  obj U := {
    carrier := {t | ∀ (y : Y) (hy : y ∈ U.unop), ComplexStalk.germ c M hy t ∈ P y}
    zero_mem' := fun y hy => by rw [at_zero]; exact (P y).zero_mem
    add_mem' := fun {s t} hs ht y hy => by
      rw [at_add]
      exact (P y).add_mem (hs y hy) (ht y hy)
    smul_mem' := fun a t ht y hy => by
      let _ := structureAt c M y
      rw [← act_germ]
      exact (P y).smul_mem (StalkRing.germ S hy a) (ht y hy) }
  map := by
    intro U V i t ht
    change ∀ (y : Y) (hy : y ∈ V.unop), ComplexStalk.germ c M hy (rst M i.unop.le t) ∈ P y
    intro y hy
    rw [at_res]
    exact ht y (i.unop.le hy)
  isSheaf := by
    intro U t ht y hy
    obtain ⟨V,i,hv,k⟩ := ht y hy
    have l : ComplexStalk.germ c M k (rst M i.le t) ∈ P y := hv y k
    rwa [at_res] at l

abbrev constrained := (condition c P).toSheafOfModules
abbrev inclusion : constrained c P ⟶ M := (condition c P).ι

def sectionOf (s : Sec M U) (h : ∀ (y : Y) (hy : y ∈ U), ComplexStalk.germ c M hy s ∈ P y) :
    Sec (constrained c P) U := ⟨s,h⟩

theorem inclusion_apply (s : Sec M U)
    (h : ∀ (y : Y) (hy : y ∈ U), ComplexStalk.germ c M hy s ∈ P y) :
    action (inclusion c P) U (sectionOf c P s h) = s := rfl

theorem mem (s : Sec (constrained c P) U) (hy : y ∈ U) :
    ComplexStalk.germ c M hy (action (inclusion c P) U s) ∈ P y :=
  (show (condition c P).toSubmodule.obj (op U) from s).property y hy
end Oka.Grauert.JetInterpolation
