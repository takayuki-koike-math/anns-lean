module

public import Oka.JointTrivialization

/-! On a reduced analytic base all higher direct images trivialize off one nowhere dense analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ImageRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T (unthick B) g)
variable {M N : SheafOfModules.{0} R}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (p : Y)
open Locality

variable (a : Atlas A) (b : Atlas B)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hf : ProperSupport f M) (hM : Coherent R M)
open CohomologicalDimension LocalRank



include a b hf hM

theorem reduced_analytic : AnalyticSubset B (singular u M) :=
  singular_analytic u M b.scalars a b hf hM rfl (Atlas.coherent b)

theorem finite_generic (n : ℕ) (U : Set Y) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ P : Set Y, P ⊆ U ∧ IsOpen P ∧ P.Nonempty ∧ ∀ x ∈ P, ∀ i < n,
      ∃ r, FreeNear (Parameter.image u M i) x r := by
  induction n with
  | zero => exact ⟨U,subset_rfl,ho,hu,fun _ _ i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨P,hp,hpo,hpn,he⟩ := ih
    obtain ⟨y,hy,r,hr⟩ := LocalRank.dense b _ (grauert_on_support u a b hf hM n) P hpo hpn
    obtain ⟨Z,hz,ho',hy'⟩ := mem_nhds_iff.mp (FreeNear.eventually _ _ hr)
    refine ⟨P ∩ Z,inter_subset_left.trans hp,hpo.inter ho',⟨y,hy,hy'⟩,?_⟩
    intro x hx i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact he x hx.1 _ h
    exact ⟨r,hz hx.2⟩

theorem dense_open : IsOpen (singular u M)ᶜ ∧ Dense (singular u M)ᶜ := by
  refine ⟨(reduced_analytic u M a b hf hM).closed.isOpen_compl,?_⟩
  intro p
  rw [mem_closure_iff]
  intro P ho hp
  obtain ⟨V,m,hv,he⟩ := finite_window u M p a b hf hM
  obtain ⟨Z,hz,_,⟨x,hx⟩,hh⟩ := finite_generic u M a b hf hM m
    (P ∩ (V : Set Y)) (ho.inter V.isOpen) ⟨p,hp,hv⟩
  refine ⟨x,(hz hx).1,(outside u M x).mpr ?_⟩
  intro i
  rcases lt_or_ge i m with hi|hi
  · exact hh _ hx i hi
  exact ⟨0,he _ (hz hx).2 i hi⟩

theorem generic :
    ∃ Z : Set Y, AnalyticSubset B Z ∧ Dense Zᶜ ∧ ∀ y ∉ Z,
      ∃ (W : Opens Y) (_ : y ∈ W) (m : ℕ) (r : ℕ → ℕ), (∀ i ≥ m, r i = 0) ∧
        ∀ i, TrivialOn (Parameter.image u M i) W (r i) :=
  ⟨singular u M,reduced_analytic u M a b hf hM,(dense_open u M a b hf hM).2,
    fun y => trivialize u M y a b hf hM⟩

end Oka.Grauert.ImageRank
