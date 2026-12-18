module

public import Oka.FibreCohomologyHomology

/-! Constructibility of the degrees of short exactness in fibre cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable (S : ShortComplex (SheafOfModules.{0} X.R))
variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)

theorem short_test (f : X ⟶ Y) (y : Y) (q : ℕ) :
    (S.map (functor f q y)).ShortExact ↔
      Function.Injective (atFibre f S.f q y) ∧ (S.map (functor f q y)).Exact ∧
      Function.Surjective (atFibre f S.g q y) := by
  let A := S.map (functor f q y)
  constructor
  · intro w
    exact ⟨(ModuleCat.mono_iff_injective A.f).mp w.mono_f, w.exact,
      (ModuleCat.epi_iff_surjective A.g).mp w.epi_g⟩
  · rintro ⟨a,b,d⟩
    exact { exact := b
            mono_f := (ModuleCat.mono_iff_injective A.f).mpr a
            epi_g := (ModuleCat.epi_iff_surjective A.g).mpr d }

include h m l n p c

theorem short_stratified :
    Stratified Y (fun y => {q | (S.map (functor f q y)).ShortExact}) := by
  have e : (fun y => {q | (S.map (functor f q y)).ShortExact}) =
      fun y => {q | Function.Injective (atFibre f S.f q y)} ∩
        ({q | (S.map (functor f q y)).Exact} ∩ {q | Function.Surjective (atFibre f S.g q y)}) :=
    funext fun y => Set.ext fun q => short_test S f y q
  rw [e]
  exact (injective S.f h m l n).combine
    ((exact_stratified S h m l n p c).combine (surjective S.g l n p c) (· ∩ ·)) (· ∩ ·)

theorem short_everywhere :
    OnCompacts Y {y | ∀ q, (S.map (functor f q y)).ShortExact} :=
  (short_stratified S h m l n p c).test (fun a => ∀ q, q ∈ a)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
