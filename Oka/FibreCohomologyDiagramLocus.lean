module

public import Oka.FibreCohomologyDiagram

/-! The whole set of specialization degrees of a complex is constructible and simultaneous in its three terms. -/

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

attribute [local instance] Projection.image_additive

theorem iso_recovers_pointMap (M : SheafOfModules.{0} X.R)
    (t : IsIso ((specialization f q y).app M)) : IsIso (pointMap f M q y) := by
  let w := (specialization f q y).app M
  exact (specialize_bijective f M q y).mp
    ⟨(ModuleCat.mono_iff_injective w).mp inferInstance, (ModuleCat.epi_iff_surjective w).mp inferInstance⟩

theorem diagram_iff (f : X ⟶ Y) (q : ℕ) (y : Y) :
    IsIso (S.mapNatTrans (specialization f q y)) ↔
      IsIso (pointMap f S.X₁ q y) ∧ IsIso (pointMap f S.X₂ q y) ∧ IsIso (pointMap f S.X₃ q y) := by
  constructor
  · intro w
    let d := S.mapNatTrans (specialization f q y)
    exact ⟨iso_recovers_pointMap S.X₁ (f := f) (q := q) (y := y) (inferInstanceAs (IsIso d.τ₁)),
      iso_recovers_pointMap S.X₂ (f := f) (q := q) (y := y) (inferInstanceAs (IsIso d.τ₂)),
      iso_recovers_pointMap S.X₃ (f := f) (q := q) (y := y) (inferInstanceAs (IsIso d.τ₃))⟩
  exact fun w => diagram_iso S w.1 w.2.1 w.2.2

include h m l n p c

theorem diagram_stratified :
    Stratified Y (fun y => {q | IsIso (S.mapNatTrans (specialization f q y))}) := by
  have e : (fun y => {q | IsIso (S.mapNatTrans (specialization f q y))}) =
      fun y => {q | IsIso (pointMap f S.X₁ q y)} ∩
        ({q | IsIso (pointMap f S.X₂ q y)} ∩ {q | IsIso (pointMap f S.X₃ q y)}) :=
    funext fun y => Set.ext fun q => diagram_iff S f q y
  rw [e]
  exact (ResidueRank.iso h m).combine
    ((ResidueRank.iso l n).combine (ResidueRank.iso p c) (· ∩ ·)) (· ∩ ·)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
