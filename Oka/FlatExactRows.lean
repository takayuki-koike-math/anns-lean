module

public import Oka.FlatExactAlong
public import Oka.FlatExactTest

/-! Relative cochain stalks satisfy the equational test for any presentation by global sections around the fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}
variable (p) (r : GoodCover R B f Ω l) (b : Atlas B)
variable [T2Space Y] [LocallyCompactSpace Y]
include r b

variable (hf : ProperSupport f M) (hM : Coherent R M) (flat : FlatAlong u M p d)
include hf hM flat

theorem GoodCover.equational {a : Fin m → Fin n → Coeff S ⊤} {z : Fin n → Coeff S ⊤}
    (h : ∀ j, ∑ i, z i * a j i = 0)
    (e : let _ := StalkRing.ring D p
         Equational (stalk S p) (StalkRing.global S p ∘ z) (fun t => StalkRing.global S p ∘ a t))
    (j : ℕ) :
    let _ := StalkRing.ring D p
    let _ := structureAt c (term u Ω l M j) p
    Equational (G c (term u Ω l M j) p) (StalkRing.global S p ∘ z)
      (fun t => StalkRing.global S p ∘ a t) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c (term u Ω l M j) p
  apply (at_term (M := M) u c Ω l p j a z).mp
  refine r.exact_along u p c d b (column_row u M h) (copies_coherent hM m)
    (copies_coherent hM n) hM (hf.mono (copies_support d hM n)) ?_ j
  intro x hx
  apply (at_source (M := M) u d x a z).mpr
  let _ := StalkRing.ring D (f x)
  let _ := structureAt d M x
  let _ := Module.compHom (G d M x) (pullAt u x)
  have : Module.Flat (stalk S (f x)) (G d M x) := flat x hx
  rw [← hx] at e
  exact e.flat _
end Oka.Grauert.Perfect
