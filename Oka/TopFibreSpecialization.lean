module

public import Oka.TopFibreSemicontinuity

/-! Base change in the highest degree is canonical for every choice of local equations and all powers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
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

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank LocalAdic
variable (hc : (D.map ⊤).comp c = b.scalars)


include a b hf hM
variable (hd : relative M p a hf ≤ q)
include hd

def equationsEquiv (P : Equations S p (maximal D p)) (hp : P.closedAt D) (n : ℕ) :
    ↥(pointLevel u M q c p b n) ≃ₗ[ℂ] ↥(cohomology u M q c p P n) :=
  (LinearEquiv.ofBijective _ (LocalAdic.top_base_change u M q c p a b hf hM hd n)).symm.trans
    (LocalAdic.topEquiv u M q c p P a b hf hp le_rfl ((relative_le u M q p a b hf).mp hd) hM n)

theorem equations_toLevel (P : Equations S p (maximal D p)) (hp : P.closedAt D)
    (n : ℕ) (v : E u q c p M) :
    equationsEquiv u M q c p a b hf hM hd P hp n (toLevel u M q c p a b n v) =
      specialize u M q c p P a hp n v := by
  let e := LinearEquiv.ofBijective _ (LocalAdic.top_base_change u M q c p a b hf hM hd n)
  let w : LocalAdic.jet u M q c p (maximal D p) n := Submodule.Quotient.mk v
  change LocalAdic.topEquiv u M q c p P a b hf hp le_rfl ((relative_le u M q p a b hf).mp hd) hM n (e.symm (e w)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem equations_transition (P : Equations S p (maximal D p)) (hp : P.closedAt D)
    (k n : ℕ) (x : pointLevel u M q c p b (k+n)) :
    equationsEquiv u M q c p a b hf hM hd P hp n (pointTransition u M q c p b k n x) =
    transition u M q c p P k n (equationsEquiv u M q c p a b hf hM hd P hp (k+n) x) := by
  obtain ⟨v,rfl⟩ := top_lift u M q c p _ a b hf (coordinates_closed D b p) le_rfl
    ((relative_le u M q p a b hf).mp hd) hM (k+n) x
  rw [pointTransition,transition_specialize]
  change equationsEquiv u M q c p a b hf hM hd P hp n (toLevel u M q c p a b n v) =
    transition u M q c p P k n (equationsEquiv u M q c p a b hf hM hd P hp (k+n)
      (toLevel u M q c p a b (k+n) v))
  rw [equations_toLevel,equations_toLevel,transition_specialize]

omit hd in
include hc in
theorem higher_zero (h : relative M p a hf < q) (n : ℕ) :
    number u M q c b n p = 0 := by
  have hd := h.le
  have e : first u M q c b p = 0 := not_not.mp fun hn =>
    (CohomologicalDimension.vanishes u M q p a b hf h (N := M) subset_rfl hM)
      ((nonzero u M q c p a b hf hM hc hd).mp hn)
  have he := estimate u M q c p a b hf hM hc hd n
  rwa [e,zero_mul,Nat.le_zero] at he

end Oka.Grauert.TopFibre
