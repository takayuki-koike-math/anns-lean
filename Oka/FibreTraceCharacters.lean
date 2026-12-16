module

public import Oka.FibreTraceBound
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Point evaluations are characters. Finite dimensionality forces each trace to be constant on connected components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


def character (a : Atlas A) (x : points Z f p) : algebra a f Z p →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (algebra a f Z p).val

theorem character_iff (a : Atlas A) (x y : points Z f p) :
    character a x = character a y ↔ Agree A f Z x.val y.val := by
  rw [agree_iff x y]
  exact ⟨fun h u hu => DFunLike.congr_fun h ⟨u,hu⟩,fun h =>
    AlgHom.ext fun u => h u.val u.property⟩

theorem finite_range (a : Atlas A) [FiniteDimensional ℂ (algebra a f Z p)]
    {u : points Z f p → ℂ} (h : Occurs A u) : (Set.range u).Finite := by
  let L := algebra a f Z p
  have : Finite (L →ₐ[ℂ] ℂ) := (linearIndependent_algHom_toLinearMap ℂ L ℂ).finite
  exact (Set.finite_range (fun e : L →ₐ[ℂ] ℂ => e ⟨u,h⟩)).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨character a x,rfl⟩)

theorem clopen_level (a : Atlas A) [FiniteDimensional ℂ (algebra a f Z p)]
    {u : points Z f p → ℂ} (h : Occurs A u) (z : ℂ) : IsClopen (u ⁻¹' {z}) := by
  refine ⟨isClosed_singleton.preimage (continuous h),isClosed_compl_iff.mp ?_⟩
  have e : (u ⁻¹' {z})ᶜ = u ⁻¹' (Set.range u \ {z}) := by
    ext x
    exact ⟨fun k => ⟨mem_range_self x,k⟩,fun k => k.2⟩
  rw [e]
  exact ((finite_range a h).subset sdiff_subset).isClosed.preimage (continuous h)

theorem agree_of_connected (a : Atlas A) [FiniteDimensional ℂ (algebra a f Z p)]
    (x y : points Z f p) (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    Agree A f Z x.val y.val := by
  rw [agree_iff x y]
  intro u hu
  exact (clopen_level a hu (u y)).connectedComponent_subset
    (show y ∈ u ⁻¹' {u y} from rfl) (ConnectedComponents.coe_eq_coe'.mp h)
end Oka.Grauert.FibrePairs
