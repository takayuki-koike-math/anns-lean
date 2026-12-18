module

public import Oka.LocalBaseFlat

/-! For local parameters, the adjacent test and the zero-th image give local freeness on the original target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Equations S p (maximal D p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (hp : P.closedAt D)

include a b hf hM

include c in
theorem free_chart :
    (∃ n, LocalRank.FreeNear (Parameter.image u M q) p n) ↔
      ∃ n, LocalRank.FreeNear (Locality.localImage u M q P.U) P.x n := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  have h := grauert_on_support (openLift u P.U) (sub_atlas a (pre f P.U))
    (sub_atlas b P.U) (hf.restrict P.U) (Open.coherent _ hM) q
  rw [← LocalRank.flat_iff D c _ p b (grauert_on_support u a b hf hM q),
    ← LocalRank.flat_iff (openThick D P.U) (subScalars P.U c) _ P.x (sub_atlas b P.U) h]
  exact (image_flat u M q c P.U P.x).symm

theorem of_adjacent (h : ExactCuts u M c p P)
    (t : Function.Surjective (LocalAdic.change u M q c p P a hp 1))
    (s : ∀ i, q = i+1 → Function.Surjective (LocalAdic.change u M i c p P a hp 1)) :
    ∃ n, LocalRank.FreeNear (Parameter.image u M q) p n := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  apply (free_chart u M q c p P a b hf hM).mpr
  exact locally_free_of_onto (openLift u P.U) (localSource (f := f) M P.U)
    q (subScalars P.U c) P.x (sub_atlas a (pre f P.U)) (sub_atlas b P.U)
    (hf.restrict P.U) (Open.coherent _ hM) h (spans P)
    ((surjective u M q c p P a hp).mp t)
    (fun i e => (surjective u M i c p P a hp).mp (s i e))

theorem adjacent_iff (h : ExactCuts u M c p P) (r : RegularSystem P)
    (t : Function.Surjective (LocalAdic.change u M (q+1) c p P a hp 1)) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M (q+1)) p n) ↔
      Function.Bijective (LocalAdic.change u M q c p P a hp 1) := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  rw [free_chart u M _ c p P a b hf hM,bijective]
  exact locally_free_iff (openLift u P.U) (localSource (f := f) M P.U)
    q (subScalars P.U c) P.x (sub_atlas a (pre f P.U)) (sub_atlas b P.U)
    (hf.restrict P.U) (Open.coherent _ hM) h (spans P)
    ((LocalBase.regular_iff D P.U P.x P.list).mp r)
    ((surjective u M _ c p P a hp).mp t)
end Oka.Grauert.LocalBase
