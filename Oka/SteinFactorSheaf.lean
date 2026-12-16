module

public import Oka.SteinFactorDescent

/-! The direct-image ring sheaf on the quotient as a sheaf of continuous complex functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
variable {j : TopCat.of X ⟶ TopCat.of W} {k : TopCat.of W ⟶ TopCat.of Y}
variable {P Q : Opens W} {w : W}
variable (h : Descent A j)


abbrev directRing (A : Functions X) (j : TopCat.of X ⟶ TopCat.of W) :=
  ((Opens.map j).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology W) (Opens.grothendieckTopology X)).obj A.R

namespace Descent

def repr (x : P) : pre j P :=
  let z := (h.quotient.surjective x.val).choose
  ⟨z,show j z ∈ P by
    rw [(h.quotient.surjective x.val).choose_spec]; exact x.property⟩

theorem image_repr (x : P) : j (h.repr x) = x.val :=
  (h.quotient.surjective x.val).choose_spec

theorem apply (x : pre j P) (s : Coeff A.R (pre j P)) :
    A.ev (h.repr ⟨j x,x.property⟩) s = A.ev x s :=
  h.constant _ s _ x (h.image_repr _)

def model : Functions W where
  R := directRing A j
  ev x := A.ev (h.repr x)
  res := by
    intro P Q i x s
    refine (A.res (pre_le j i) (h.repr x) s).trans ?_
    exact h.constant _ s _ _ ((h.image_repr x).trans (h.image_repr ⟨x.val,i x.property⟩).symm)
  ext := by
    intro P s t e
    change (show Coeff A.R (pre j P) from s) = t
    apply A.ext
    exact fun x => (h.apply x s).symm.trans ((e ⟨j x,x.property⟩).trans (h.apply x t))
  cont := by
    intro P s
    apply (h.quotient.restrictPreimage_isOpen P.isOpen).continuous_iff.mpr
    let v := fun x : pre j P => A.ev (h.repr ⟨j x,x.property⟩) s
    have e : v = fun x : pre j P => A.ev x s := funext fun x => h.apply x s
    change Continuous v
    rw [e]
    exact A.cont _

def projection : Map A h.model j where
  ringMap := 𝟙 _
  ev _ x := (h.apply x _).symm

theorem projection_iso : IsIso h.projection.ringMap := inferInstanceAs (IsIso (𝟙 (directRing A j)))

def descended (k : TopCat.of W ⟶ TopCat.of Y) (g : Map A B (j ≫ k)) : Map h.model B k := by
  apply Map.ofPull
  intro V s
  refine ⟨pull g.ringMap V s,fun x => ?_⟩
  refine (g.ev s (h.repr x)).trans ?_
  exact congrArg (fun z : V => B.ev z s) (Subtype.ext (congrArg k (h.image_repr x)))

end Descent
end Oka.Grauert.SteinFactor
