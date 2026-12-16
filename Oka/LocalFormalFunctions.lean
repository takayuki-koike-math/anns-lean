module

public import Oka.LocalCompletionModel
public import Oka.GrauertProperSupport

/-! Formal functions for an arbitrary ideal of the analytic local ring without global equations. -/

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

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)


include a b hf hM

theorem formal_functions : Function.Bijective (compare u M q c p P) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  exact (Adic.formal_functions (openLift u P.U) (localSource (f := f) M P.U) q (subScalars P.U c) P.x P.list
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM)).comp
      (model u M q c p P).bijective

def directEquiv : completion u M q c p I ≃ₗ[ℂ] directSystem u M q c p P :=
  LinearEquiv.ofBijective _ (formal_functions u M q c p P a b hf hM)

theorem directEquiv_into (v : E u q c p M) (n : ℕ) :
    (directEquiv u M q c p P a b hf hM (toCompletion u M q c p I v)).val n =
      toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P v) :=
  compare_into u M q c p P v n

theorem separated (hi : I ≠ ⊤) :
    Function.Injective (toCompletion u M q c p I) :=
  StalkModule.separated c _ p D b (grauert_on_support u a b hf hM q).1 I hi

theorem detects (hi : I ≠ ⊤) (v w : E u q c p M) :
    v = w ↔ ∀ n, toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P v) =
      toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P w) := by
  refine ⟨by rintro rfl; exact fun _ => rfl,fun h => ?_⟩
  apply separated u M q c p a b hf hM hi
  apply (formal_functions u M q c p P a b hf hM).injective
  exact Subtype.ext (funext fun n => (compare_into u M q c p P v n).trans
    ((h n).trans (compare_into u M q c p P w n).symm))

def independence (P' : Equations S p I) :
    directSystem u M q c p P ≃ₗ[ℂ] directSystem u M q c p P' :=
  (directEquiv u M q c p P a b hf hM).symm.trans (directEquiv u M q c p P' a b hf hM)

theorem independent (P' : Equations S p I) (v : completion u M q c p I) :
    independence u M q c p P a b hf hM P' (compare u M q c p P v) = compare u M q c p P' v := by
  change directEquiv u M q c p P' a b hf hM
    ((directEquiv u M q c p P a b hf hM).symm (directEquiv u M q c p P a b hf hM v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end Oka.Grauert.LocalAdic
