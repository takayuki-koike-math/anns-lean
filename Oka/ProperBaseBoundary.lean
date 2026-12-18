module

public import Oka.ProperBaseComparison

/-! Compatibility with connecting maps of arbitrary short exact sequences, including the sign convention. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

theorem left_id (q : ℕ) (x : source σ c p M q) :
    leftMap σ c p (𝟙 M) q x = x := by
  change morph c p (((direct σ).rightDerived q).map (𝟙 M)) x = x
  rw [CategoryTheory.Functor.map_id,ComplexStalk.id]

theorem right_id (q : ℕ) (x : target f p M q) :
    rightMap f p (𝟙 M) q x = x := by
  have t : traceMap f p (𝟙 M) = 𝟙 _ := by
    unfold traceMap CompactTrace.map
    rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rw [rightMap,t,Sheaf.H.map_id_apply]

variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)

include e in
theorem to_resolution : ∃ a : C ⟶ resolution C.X₁, a.τ₁ = 𝟙 C.X₁ := by
  have := e.mono_f
  have := e.epi_g
  let b := Injective.factorThru (Injective.ι C.X₁) C.f
  have i : C.f ≫ b = (resolution C.X₁).f := Injective.comp_factorThru _ _
  have j : C.f ≫ b ≫ (resolution C.X₁).g = 0 := by
    rw [← Category.assoc,i,ShortComplex.zero]
  refine ⟨ShortComplex.homMk (𝟙 C.X₁) b (e.exact.desc _ j) ?_ (e.exact.g_desc _ j).symm,rfl⟩
  rw [Category.id_comp,i]

variable [T2Space X] (h : ProperAt f p)

theorem boundary_formula (q : ℕ) (x : source σ c p C.X₃ q) :
    equiv σ c p C.X₁ h (q+1) (boundary σ c p e q x) =
      fibreBoundary f p e q (equiv σ c p C.X₃ h q x) := by
  obtain ⟨a,ha⟩ := to_resolution e
  have b := boundary_natural σ c p e (resolution_exact C.X₁) q a x
  have r := fibreBoundary_natural f p e (resolution_exact C.X₁) q a
    (equiv σ c p C.X₃ h q x)
  rw [ha,left_id] at b
  rw [ha,right_id] at r
  rw [b,resolution_formula,natural,r]
end Oka.Grauert.ProperBase
