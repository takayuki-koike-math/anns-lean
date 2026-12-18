module

public import Oka.NormalizeRegularChart

/-! Separate one sheet over a small neighborhood without assuming a local product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {b c : Branch A → ℂ}

/-- Shrink an indicated neighborhood of one branch to a sheet that is both open
and relatively closed over a sufficiently small neighborhood in the base. -/
theorem isolate [T2Space X] (a : Atlas A) (w : Branch A)
    {F : Branch A → Prop} (h : ∀ᶠ z in 𝓝 w, F z) :
    ∃ U : Opens (Branch A), w ∈ U ∧ (∀ z ∈ U, F z) ∧
      ∀ᶠ y in 𝓝 w.base, ∀ z : Branch A, z.base = y →
        z ∈ U ∨ (∀ᶠ t in 𝓝 z, t ∉ U) := by
  obtain ⟨O,hO,ho,hw⟩ := mem_nhds_iff.mp h
  obtain ⟨N,hN,e⟩ := (finite a w.base).t2_separation
  let i : fibre A w.base := ⟨w,rfl⟩
  let U : Opens (Branch A) := ⟨N i ∩ O,(hN i).2.inter ho⟩
  have u : w ∈ U := ⟨(hN i).1,hw⟩
  have t : ∀ z : Branch A, z.base = w.base → z ∈ (U : Set (Branch A)) ∪ interior (U : Set _)ᶜ := by
    intro z hz
    by_cases eq : z = w
    · exact Or.inl (eq.symm ▸ u)
    right
    let j : fibre A w.base := ⟨z,hz⟩
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [(hN j).2.mem_nhds (hN j).1] with y hy hu
    exact eq (e.elim_set j.property i.property y hy hu.1)
  refine ⟨U,u,fun _ hy => hO hy.2,?_⟩
  filter_upwards [shrink (U.isOpen.union isOpen_interior) t] with x hx z hz
  exact (hx z hz).imp id mem_interior_iff_mem_nhds.mp

/-- This dense open subset is defined without knowing that all branch points
admit analytic charts. -/
def main (A : Functions X) : Set (Branch A) := Branch.base ⁻¹' reg A

theorem main_open (A : Functions X) : IsOpen (main A) :=
  (open_reg A).preimage (continuous_base A)

theorem main_dense (a : Atlas A) : Dense (main A) := dense_lifts a

def BoundedHol (A : Functions X) (w : Branch A) (b : Branch A → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 w, z ∈ main A → Hol (functions A) z b ∧ ‖b z‖ ≤ C
end Oka.Grauert.Normalize
