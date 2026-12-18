module

public import Oka.FlatnessManifold

/-! Flatness in dimensions zero and one on the target. In dimension one the only test is absence of torsion for the pulled-back parameter. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Coordinate RegularSequence ManifoldBase ComplexStalk StalkRing StalkModule
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

open scoped TensorProduct


theorem empty (M : Type) [AddCommGroup M] [Module R M] {l : List R}
    (h : l.length = 0) : Cancels M l := by
  intro i
  have := i.isLt
  omega

theorem one (M : Type) [AddCommGroup M] [Module R M] {l : List R}
    (h : l.length = 1) :
    Cancels M l ↔ ∀ r ∈ l, Function.Injective (fun v : M => r • v) := by
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp h
  simp only [singleton, List.mem_singleton, forall_eq]

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d n : ℕ} [ChartedSpace (Fin d → ℂ) X] [ChartedSpace (Fin n → ℂ) Y]
variable [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable {D : Opens X} {U : Opens Y}
variable {f : D → U} (g : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ f)
variable (M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D))

theorem over_point (x : D) (hM : M.IsFiniteType) (hn : n = 0) : FlatAt g M x := by
  let _ := StalkRing.ring (unthick (manifold (Fin d → ℂ) D)) x
  let _ := structureAt (coefficients D d) M x
  exact (at_iff g M x hM).mpr (empty (G (coefficients D d) M x)
    ((parameter_count g x).trans hn))

def TorsionFreeAt (x : D) : Prop :=
  let _ := StalkRing.ring (unthick (manifold (Fin d → ℂ) D)) x
  let _ := structureAt (coefficients D d) M x
  ∀ r ∈ parameters g x, Function.Injective (fun v : G (coefficients D d) M x => r • v)

theorem over_curve (x : D) (hM : M.IsFiniteType) (hn : n = 1) :
    FlatAt g M x ↔ TorsionFreeAt g M x := by
  let _ := StalkRing.ring (unthick (manifold (Fin d → ℂ) D)) x
  let _ := structureAt (coefficients D d) M x
  exact (at_iff g M x hM).trans (one (G (coefficients D d) M x)
    ((parameter_count g x).trans hn))
end
end Oka.Grauert.Flatness
