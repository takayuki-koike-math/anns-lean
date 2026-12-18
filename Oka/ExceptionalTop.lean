module

public import Oka.ExceptionalStages

/-! In the highest relevant degree a single finite order, bounded by the global cohomology dimension, suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

abbrev hdim (M : SheafOfModules.{0} R) :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  Module.finrank ℂ ((under M).H q)

include a b H hf hM hc i

theorem length_le (he : E.Finite) (p : E) : length u q c M p.val ≤ hdim u q c M := by
  let _ := he.fintype
  have e : hdim u q c M = ∑ t : E, length u q c M t.val :=
    dimension u q c a b H hf hM hc i he
  rw [e]
  exact Finset.single_le_sum (f := fun t : E => length u q c M t.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

include d in
theorem top_level (ht : ∀ p : E, CohomologicalDimension.relative M p.val a hf ≤ q)
    {n : ℕ} (hn : ∀ p : E, length u q c M p.val ≤ n) :
    Function.Bijective (stages u q c a b M E n) := by
  have e (p : E) := top_bijective u q c a b hf hM (finite_germ u q c a b hf hM hc i d p.val)
    (ht p) (hn p)
  exact ⟨stages_injective u q c a b H hf hM i d (fun p => (e p).1),
    stages_surjective u q c a b H hf hM i d (fun p => (e p).2)⟩

theorem top_order (he : E.Finite)
    (ht : ∀ p : E, CohomologicalDimension.relative M p.val a hf ≤ q)
    {n : ℕ} (hn : hdim u q c M ≤ n) :
    Function.Bijective (stages u q c a b M E n) :=
  top_level u q c a b H hf hM hc i (Leray.isolated_of he.isClosed he.isDiscrete) ht
    (fun p => (length_le u q c a b H hf hM hc i he p).trans hn)

theorem top_transition (he : E.Finite)
    (ht : ∀ p : E, CohomologicalDimension.relative M p.val a hf ≤ q)
    {n : ℕ} (hn : hdim u q c M ≤ n) (k : ℕ) :
    Function.Bijective (transition u q c b M E k n) := by
  have e := top_order u q c a b H hf hM hc i he ht hn
  have h := top_order u q c a b H hf hM hc i he ht (hn.trans (Nat.le_add_left n k))
  constructor
  · intro x y heq
    obtain ⟨v,rfl⟩ := h.2 x
    obtain ⟨w,rfl⟩ := h.2 y
    rw [transition_stages,transition_stages] at heq
    exact congrArg _ (e.1 heq)
  · intro x
    obtain ⟨v,rfl⟩ := e.2 x
    exact ⟨_,transition_stages u q c a b k n v⟩
end Oka.Grauert.Exceptional
