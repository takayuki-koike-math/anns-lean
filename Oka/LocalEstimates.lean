module

public import Oka.LocalChange

/-! The kernel and image estimates for the map from the original stalk to cohomology of the formal fibre, simultaneously in all degrees. -/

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


theorem kernel_le {n j : ℕ} (e : Adic.Estimate (openLift u P.U) (localSource (f := f) M P.U)
    (subScalars P.U c) P.x
    (mixed P.list j) (mixed P.list n)) :
    (specialize u M q c p P a hp j).ker ≤ filtration u M q c p I n := by
  intro v hv
  apply (mem_filtration u M q c p P v n).mpr
  exact e.kernel q _ ((specialize_zero u M q c p P a hp j v).mp hv)

theorem range_le (k n : ℕ) :
    (specialize u M q c p P a hp n).range ≤ (transition u M q c p P k n).range := by
  rintro _ ⟨v,rfl⟩
  exact ⟨_,transition_specialize u M q c p P a hp k n v⟩

theorem stable_range {n k : ℕ} (e : Adic.Estimate (openLift u P.U) (localSource (f := f) M P.U)
    (subScalars P.U c) P.x
    (mixed P.list (k+n)) (mixed P.list n)) :
    (transition u M q c p P k n).range = (specialize u M q c p P a hp n).range := by
  refine le_antisymm ?_ (range_le u M q c p P a hp k n)
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := (excision u M q c p P a hp (k+n)).surjective x
  obtain ⟨y,hy⟩ := e.lift q ⟨x,rfl⟩
  obtain ⟨v,rfl⟩ := (germOpen u M q c p P).surjective y
  exact ⟨v,(congrArg (excision u M q c p P a hp n) hy).trans
    (commute u M q c p P a hp k n x).symm⟩

variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a hp b hf hM

theorem estimates (n : ℕ) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ q : ℕ,
      (specialize u M q c p P a hp (k+n)).ker ≤ filtration u M q c p I n ∧
      (transition u M q c p P k n).range = (specialize u M q c p P a hp n).range := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  obtain ⟨j,_,e⟩ := Adic.estimate (openLift u P.U) (localSource (f := f) M P.U)
    (subScalars P.U c) P.x (sub_atlas a (pre f P.U)) (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM)
    P.list n
  refine ⟨j-n,fun k hk q => ?_⟩
  have h := e.deeper (mixed_le P.list (show j ≤ k+n by omega))
  exact ⟨kernel_le u M q c p P a hp h,stable_range u M q c p P a hp h⟩

end Oka.Grauert.LocalAdic
