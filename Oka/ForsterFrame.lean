module

public import Oka.ForsterControl
public import Oka.StalkGenerationOpen
public import Oka.RestrictionGlue

/-! Finite systems of global sections with local coefficient lifts, and their evaluation on an entire stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

abbrev atGerm (s : Sec M ⊤) (x : X) : G X.scalars M x :=
  ComplexStalk.germ X.scalars M (show x ∈ (⊤ : Opens X) from trivial) s

structure Frame (M : SheafOfModules.{0} X.R) (n : ℕ) where
  U : Opens X
  I : Type
  finite : Fintype I
  V : let _ := finite; Opens (Coordinates.space I)
  P : let _ := finite; Patch U V
  s : Fin n → Sec M ⊤

attribute [instance] Frame.finite
namespace Frame

variable (F : Frame M n)

abbrev Row := Fin n → B F.V

def sectionOf (a : F.Row) : Sec M F.U :=
  ∑ i, F.P.coeff (a i) • rst M le_top (F.s i)

def value (h : x ∈ F.U) (a : F.Row) : G X.scalars M x :=
  ComplexStalk.germ X.scalars M h (F.sectionOf a)

def matrix (h : x ∈ F.U) (a : F.Row) : Fin n → X.LocalRing x :=
  fun i => F.P.atPoint ⟨x,h⟩ (a i)

theorem formula (h : x ∈ F.U) (a : F.Row) :
    F.value h a = combine X.scalars F.s trivial (F.matrix h a) :=
  (combine_germs X.scalars F.s le_top h (fun i => F.P.coeff (a i))).symm

theorem scaled (h : x ∈ F.U) (z : ℂ) (a : F.Row) :
    F.value h (z • a) = z • F.value h a := by
  let _ := StalkModule.structureAt X.scalars M x
  have t : F.matrix h (z • a) = X.scalarAt x z • F.matrix h a := by
    funext i
    simp only [matrix,Pi.smul_apply,Algebra.smul_def,map_mul]
    exact congrArg (· * _) (F.P.at_scalar ⟨x,h⟩ z)
  rw [F.formula,t,map_smul,F.formula]
  exact StalkModule.constant_action _ _ _ _ _

end Frame
end Oka.Grauert.Forster
