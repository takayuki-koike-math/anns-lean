module

public import Oka.ForsterCover

/-! Uniform finite generation of coherent sheaves on Stein spaces, with n + d global generators and an intrinsic converse. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem generators (H : IsStein X.A) (m : Coherent X.R M)
    (D : ChartsLE X d) (N : BoundedBy M n) :
    ∃ s : Fin (n+d) → Sec M ⊤, Thickening.Generates M s :=
  (cover H m D N).some.generators H m

theorem finite_iff (H : IsStein X.A) (m : Coherent X.R M) (D : ChartsLE X d) :
    (∃ (r : ℕ) (s : Fin r → Sec M ⊤), Thickening.Generates M s) ↔
    ∃ n : ℕ, BoundedBy M n := by
  constructor
  · rintro ⟨r,s,g⟩
    exact ⟨r,lower_bound s g⟩
  rintro ⟨n,h⟩
  exact ⟨n+d,generators H m D h⟩
end Oka.Grauert.Forster
