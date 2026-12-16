module

public import Oka.PointCohomology
public import Oka.PointBase
public import Oka.GrauertManifold

/-! Cartan–Serre finiteness for ordinary sheaf cohomology of compact reduced complex spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Serre
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
variable {A : Functions X} {M : SheafOfModules.{0} A.R}



/-- On a compact complex space the cohomology of a coherent analytic module
is finite dimensional in every degree. The complex action is induced by
multiplication by constant functions, on the underlying abelian sheaf. -/
theorem cartan_serre (a : Atlas A) (hM : Coherent A.R M) (q : ℕ) :
    let _ := complexModule a.scalars M q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf _).obj M).H q) := by
  let _ : Nonempty Pt := ⟨⟨0,trivial⟩⟩
  let g := toPoint (terminal X) a point
  have h := proper_coherent g a point_atlas proper_terminal hM q
  have hh := finite_of_direct g.ringMap point_atlas.scalars point_atlas.scalars_onto q h.1
  rw [g.scalars a point_atlas] at hh
  exact hh

theorem cartan_serre_local (a : LocalEmbeddings A) (hM : Coherent A.R M) (q : ℕ) :
    let _ := complexModule a.atlas.scalars M q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf _).obj M).H q) :=
  cartan_serre a.atlas hM q

section
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {d : ℕ}
variable [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ Y]
variable (D : Opens Y) [CompactSpace D] [SecondCountableTopology D]

theorem cartan_serre_manifold {N : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)}
    (hN : Coherent _ N) (q : ℕ) :
    let _ := complexModule (R := structureSheaf (E := Fin d → ℂ) D) (manifold_atlas D).scalars N q
    FiniteDimensional ℂ (((SheafOfModules.toSheaf _).obj N).H q) :=
  cartan_serre (manifold_atlas D) hN q

end

end Oka.Grauert
