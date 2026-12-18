module

public import Oka.VariationRegular

/-! At a point of the support, flatness over a positive-dimensional smooth base excludes a locally constant map. The converse holds for torsion-free modules over a domain and a curve base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Variation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence Flatness
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (x : X)
variable (M) (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (P : Equations S (f x) (maximal D (f x)))
variable (hM : M.IsFiniteType) (r : LocalBase.RegularSystem P) (e : P.closedAt D)

def NonconstantAt {X Y : Type} [TopologicalSpace X] (f : X → Y) (x : X) : Prop :=
  ¬ ∀ᶠ y in 𝓝 x, f y = f x

def DomainAt (T : Thickening R A) (x : X) : Prop :=
  let _ := StalkRing.ring T x
  IsDomain (stalk R x)

def TorsionFree (T : Thickening R A) (M : SheafOfModules.{0} R)
    (d : ℂ →+* Coeff R ⊤) (x : X) : Prop :=
  let _ := StalkRing.ring T x
  let _ := structureAt d M x
  Module.IsTorsionFree (stalk R x) (G d M x)

theorem torsion_free (T : Thickening R A) (h : LocalRank.FreeAt d M x) :
    TorsionFree T M d x := by
  let _ := StalkRing.ring T x
  let _ := structureAt d M x
  let _ : Module.Free (stalk R x) (G d M x) := h
  exact inferInstanceAs (Module.IsTorsionFree (stalk R x) (G d M x))

include a b hM r e

theorem nonconstant (n : 0 < P.list.length) (s : x ∈ moduleSupport M)
    (k : FlatOver u M d x) : NonconstantAt f x := by
  let _ := StalkRing.ring T x
  let _ := structureAt d M x
  have w := (Flatness.criterion u M d x a b P hM r).mp k
  intro h
  exact not_all_nil (G d M x) (l := Flatness.pulled u x P) w
    (by rwa [Flatness.length]) (fun t => (stalk_zero_iff d x hM).mp t s)
    ((constant_iff u x P e).mp h)

theorem flat_curve (n : P.list.length = 1) (i : DomainAt T x) (t : TorsionFree T M d x)
    (v : NonconstantAt f x) : FlatOver u M d x := by
  let _ := StalkRing.ring T x
  let _ := structureAt d M x
  let _ : IsDomain (stalk R x) := i
  let _ : Module.IsTorsionFree (stalk R x) (G d M x) := t
  apply (Flatness.criterion u M d x a b P hM r).mpr
  exact regular_one (G d M x) ((Flatness.length u x P).trans n)
    (fun h => v ((constant_iff u x P e).mpr h))
end Oka.Grauert.Variation
