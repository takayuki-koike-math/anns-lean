module

public import Oka.SupportBoundaryDiagram

/-! Transport of the kernel of a boundary map and its behavior on morphisms of short exact sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact) (k : ProperSupport f C.X₂)
variable [T2Space X]

theorem boundary_kernel (q : ℕ) (x : source σ c p C.X₃ q) :
    boundary σ c p e q x = 0 ↔
    fibreBoundary f p e q (equiv σ c p C.X₃ (last e k) q x) = 0 := by
  rw [boundary_exact,fibreBoundary_exact]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨equiv σ c p C.X₂ k q y,(natural σ c p k (last e k) C.g q y).symm⟩
  rintro ⟨y,hy⟩
  obtain ⟨b,rfl⟩ := (equiv σ c p C.X₂ k q).surjective y
  exact ⟨b,(equiv σ c p C.X₃ (last e k) q).injective
    ((natural σ c p k (last e k) C.g q b).trans hy)⟩

theorem boundary_eq (q : ℕ) (x y : source σ c p C.X₃ q) :
    boundary σ c p e q x = boundary σ c p e q y ↔
    fibreBoundary f p e q (equiv σ c p C.X₃ (last e k) q x) =
    fibreBoundary f p e q (equiv σ c p C.X₃ (last e k) q y) := by
  have t := boundary_kernel σ c p e k q (x-y)
  rw [map_sub,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at t
  exact t

variable {D : ShortComplex (SheafOfModules.{0} R)} (v : D.ShortExact)
variable (l : ProperSupport f D.X₂) (a : C ⟶ D)

theorem through_row (q : ℕ) (x : source σ c p C.X₃ q) :
    fibreBoundary f p v q
      (equiv σ c p D.X₃ (last v l) q (leftMap σ c p a.τ₃ q x)) =
    rightMap f p a.τ₁ (q+1)
      (fibreBoundary f p e q (equiv σ c p C.X₃ (last e k) q x)) := by
  rw [natural]
  exact fibreBoundary_natural f p e v q a _
end Oka.Grauert.SupportTrace
