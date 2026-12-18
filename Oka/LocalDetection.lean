module

public import Oka.LocalFiniteTest
public import Oka.OpenSupportEquality
public import Oka.AdicStalkSupport

/-! A uniform pair of infinitesimal levels detects all higher direct images on the original topological fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)


include a hp in
theorem transition_zero (k n : ℕ) :
    transition u M q c p P k n = 0 ↔
      step (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed_le P.list (Nat.le_add_left n k)) = 0 := by
  have e (v) := commute u M q c p P a hp k n v
  constructor
  · intro h
    refine LinearMap.ext fun v => (excision u M q c p P a hp n).injective ?_
    change excision u M q c p P a hp n ((images (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list).arrows k n v) =
      excision u M q c p P a hp n 0
    rw [← e,h,LinearMap.zero_apply,map_zero]
  · intro h
    refine LinearMap.ext fun v => ?_
    obtain ⟨v,rfl⟩ := (excision u M q c p P a hp (k+n)).surjective v
    have d : (images (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list).arrows k n = 0 := h
    rw [e,d,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a hp b hf hM

theorem detection (hi : I ≤ maximal D p) :
    ∃ n ≥ 1, ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      transition u M q c p P k n = 0 ↔ p ∉ moduleSupport (Parameter.image u M q) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  obtain ⟨n,hn,m,hm,e⟩ := Adic.detect (openLift u P.U) (localSource (f := f) M P.U)
    (subScalars P.U c) P.x P.list (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM)
    ((P.vanishes_iff D).mpr hi)
  refine ⟨n,hn,m-n,fun k hk q => ?_⟩
  exact (transition_zero u M q c p P a hp k n).trans
    ((e (k+n) (by omega) q (Nat.le_add_left n k)).trans (not_congr (image_support u P.U P.x M q)))

end Oka.Grauert.LocalAdic
