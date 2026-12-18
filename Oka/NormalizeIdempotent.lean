module

public import Oka.NormalizeNormalChart

/-! Global isomorphism for a normal space, idempotence, and the full normal locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

def normalHomeomorph (a : Atlas A) (n : Normal A) : Branch A ≃ₜ X where
  toFun := Branch.base
  invFun := lift a
  left_inv w := (show NormalAt A w.base from n w.base).lift_eq a
  right_inv := base_lift a
  continuous_toFun := continuous_base A
  continuous_invFun := continuous_iff_continuousAt.mpr fun p =>
    (show NormalAt A p from n p).continuous a

def inverseMap (a : Atlas A) (n : Normal A) :
    Grauert.Map A (functions A) (SteinFactor.hom (normalHomeomorph a n).symm) :=
  ofHol fun p _ h => (show NormalAt A p from n p).pull a h

theorem normal_iso (a : Atlas A) (n : Normal A) :
    Chart (functions A) A (normalHomeomorph a n) :=
  SteinFactor.biholomorphic (e := normalHomeomorph a n)
    (projectionMap A) (inverseMap a n)

theorem normalize_twice [T2Space X] [LocallyCompactSpace X] (a : Atlas A) :
    Chart (functions (functions A)) (functions A)
      (normalHomeomorph (atlas a) (normal a)) :=
  normal_iso (atlas a) (normal a)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

def normalOpen (a : Atlas A) : Opens X := ⟨{p | NormalAt A p},normal_open a⟩

def overNormal (a : Atlas A) : above A (normalOpen a) ≃ₜ normalOpen a :=
  normalEquiv a (fun _ h => h)

theorem over_normal_iso (a : Atlas A) :
    Chart (onOpen (functions A) (above A (normalOpen a))) (onOpen A (normalOpen a))
      (overNormal a) :=
  normal_chart a (fun _ h => h)
end Oka.Grauert.Normalize
