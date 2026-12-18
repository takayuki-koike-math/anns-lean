module

public import Oka.RegularSystem
public import Oka.RegularRange
public import Oka.ParameterZeroth

/-! Adjacent specialization maps and local freeness, including the zero-th direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.RegularSequence
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {z w : Coeff S ⊤} {l m : List (Coeff S ⊤)}


theorem zeroth (h : Resolves u M c p l) : Stagewise u M 0 c p l := by
  induction l generalizing M with
  | nil => exact trivial
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := (resolves_cons u M c p).mp h
    exact (stagewise_cons u M 0 c p).mpr ⟨factor_zero u M c p hz,ih _ hl⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
include a b hf hM

theorem locally_free_of_onto (h : Resolves u M c p l) (e : Spans D p l)
    (t : Function.Surjective (Adic.compare u M q c p l))
    (s : ∀ i, q = i+1 → Function.Surjective (Adic.compare u M i c p l)) :
    ∃ n, LocalRank.FreeNear (Parameter.image u M q) p n := by
  have v := vanishes D p e
  have k : Stagewise u M q c p l := by
    cases q with
    | zero => exact zeroth u M c p h
    | succ i =>
      exact stagewise_of_onto u M i c p a b hf hM h v
        ((onto_iff u M i c p l).mp (s i rfl))
  have g := grauert_on_support u a b hf hM q
  exact (LocalRank.free_iff D c _ p g).mp (free_at D c p b g.1 e
    ((stagewise_iff u M q c p a b hf hM h v ((onto_iff u M q c p _).mp t)).mp k))

theorem locally_free_iff (h : Resolves u M c p l) (e : Spans D p l)
    (r : BaseRegular D p l) (t : Function.Surjective (Adic.compare u M (q+1) c p l)) :
    (∃ n, LocalRank.FreeNear (Parameter.image u M (q+1)) p n) ↔
      Function.Bijective (Adic.compare u M q c p l) :=
  (free_near D c p b (grauert_on_support u a b hf hM _) e r).symm.trans
    (adjacent u M q c p a b hf hM h (vanishes D p e) t).symm

theorem all_degrees (h : Resolves u M c p l) (e : Spans D p l)
    (r : BaseRegular D p l) :
    (∀ i, ∃ n, LocalRank.FreeNear (Parameter.image u M i) p n) ↔
      ∀ i, Function.Surjective (Adic.compare u M i c p l) := by
  constructor
  · intro t i
    exact (compare_of_flat u M i c p h r (fun j _ _ =>
      (LocalRank.flat_iff D c _ p b (grauert_on_support u a b hf hM j)).mpr (t j))).2
  · intro t i
    exact locally_free_of_onto u M i c p a b hf hM h e (t i) (fun j _ => t j)
end Oka.Grauert.RegularSequence
