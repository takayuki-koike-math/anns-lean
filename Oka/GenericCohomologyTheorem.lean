module

public import Oka.GenericCohomologyChange

/-! Generic cohomology and base change in every degree over a reduced base. No flatness assumption on the input. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Generic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing StalkModule RegularSequence RelativeFlatness
open scoped ENat
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable {j : W ⟶ X} {g : W ⟶ Z} {i : Z ⟶ Y} {y : Y} {q n r : ℕ}
variable {E F : Set Y} {U : Opens Y}

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem window (t : y ∉ exceptional f M) :
    ∃ U : Opens Y, y ∈ U ∧ (∀ z ∈ U, z ∉ exceptional f M) ∧
      (∃ n, ∀ q ≥ n, dimension f M q y = 0) ∧
      (∀ q, ImageRank.TrivialOn ((image f q).obj M) U (dimension f M q y)) ∧
      ∀ z ∈ U, ∀ q, dimension f M q z = dimension f M q y := by
  obtain ⟨V,v,n,r,l,a⟩ := ImageRank.trivialize f.lift M y X.atlas Y.atlas h m
    (fun p => t (Or.inr p))
  let D : Opens Y := ⟨(exceptional f M)ᶜ,(analytic h m).closed.isOpen_compl⟩
  have e (z : Y) (w : z ∈ V) (u : z ∉ exceptional f M) (q : ℕ) :
      dimension f M q z = r q :=
    dimension_of_free h m u ⟨V,w,a q⟩
  refine ⟨V ⊓ D,⟨v,t⟩,fun _ b => b.2,
    ⟨n,fun q b => (e y v t q).trans (l q b)⟩,?_,?_⟩
  · intro q
    rw [e y v t]
    exact ImageRank.TrivialOn.cut _ (a q) inf_le_left
  intro z w q
  exact (e z w.1 w.2 q).trans (e y v t q).symm

theorem locally_constant (t : y ∉ exceptional f M) :
    ∀ᶠ z in 𝓝 y, ∀ q, dimension f M q z = dimension f M q y := by
  obtain ⟨U,u,_,_,_,b⟩ := window h m t
  filter_upwards [U.isOpen.mem_nhds u] with z hz using b z hz

theorem generic (b : ∀ y : Y, IsReduced (Y.LocalRing y)) :
    ∃ E : Set Y, AnalyticSubset Y.A E ∧ Dense Eᶜ ∧
      (∀ y ∉ E, FlatAlong f.lift M y X.scalars ∧
        (∀ q, Function.Bijective (Cohomology.beta f M q y)) ∧
        ∃ U : Opens Y, y ∈ U ∧ (∀ z ∈ U, z ∉ E) ∧
          (∃ n, ∀ q ≥ n, dimension f M q y = 0) ∧
          (∀ q, ImageRank.TrivialOn ((image f q).obj M) U (dimension f M q y)) ∧
          ∀ z ∈ U, ∀ q, dimension f M q z = dimension f M q y) ∧
      ∀ (Z : AnalyticSpace) (i : Z ⟶ Y), (∀ z, i.base z ∉ E) →
        ∀ q, IsIso (BaseChange.comparison f i q M) :=
  ⟨exceptional f M,analytic h m,dense h m b,fun y t =>
    ⟨((outside f M y).mp t).1,specialization h m t,window h m t⟩,
    fun _ i t => comparison h m i t⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Generic
