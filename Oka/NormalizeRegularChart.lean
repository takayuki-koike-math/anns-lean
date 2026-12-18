module

public import Oka.NormalizeRegularModel
public import Oka.SteinFactorUniqueness

/-! Over the regular locus the projection is a biholomorphic identification of the two spaces with functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}

def regularOpen (A : Functions X) : Opens X := ⟨reg A,open_reg A⟩

abbrev overReg (A : Functions X) := pre (projection A) (regularOpen A)

theorem hol_open_iff {x : U} {F : U → ℂ} : Hol (onOpen A U) x F ↔
    ∃ f : X → ℂ, Hol A x.val f ∧ ∀ y : U, f y = F y := by
  constructor
  · intro h
    let g := Function.extend (Subtype.val : U → X) F (fun _ => 0)
    have e : ∀ y : U, g y = F y := Subtype.val_injective.extend_apply F _
    refine ⟨g,hol_onOpen.mp ?_,e⟩
    exact h.congr (Eventually.of_forall fun y => (e y).symm)
  rintro ⟨f,h,t⟩
  exact (hol_onOpen.mpr h).congr (Eventually.of_forall t)

def regInverse (a : Atlas A) :
    Grauert.Map (onOpen A (regularOpen A)) (onOpen (functions A) (overReg A))
      (SteinFactor.hom (regularEquiv a).symm) := by
  apply ofHol
  intro x b hb
  obtain ⟨f,hf,e⟩ := hol_open_iff.mp hb
  have h : Hol (functions A) (lift a x.val) f := hf
  have r : (lift a x.val).base ∈ reg A := by rw [base_lift]; exact x.property
  have s := hol_lift a h r
  rw [base_lift] at s
  exact hol_open_iff.mpr ⟨_,s,fun y => e ((regularEquiv a).symm y)⟩

theorem regular_chart (a : Atlas A) :
    Chart (onOpen (functions A) (overReg A)) (onOpen A (regularOpen A)) (regularEquiv a) :=
  SteinFactor.biholomorphic (e := regularEquiv a)
    (Locality.sub_map (projectionMap A) (regularOpen A)) (regInverse a)
end Oka.Grauert.Normalize
