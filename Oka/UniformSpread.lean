module

public import Oka.UniformTuples

/-! A single neighbourhood propagates every relation of membership in a fixed finite span, even for an uncountable family of test sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

abbrev spanOf (s : T → Sec M ⊤) (x : X) : JetInterpolation.Part c M x :=
  familyAt c s (show x ∈ (⊤ : Opens X) from trivial)

variable (hM : Coherent R M)
include D a hM

theorem membership (s : I → Sec M ⊤) (hp : p ∈ U) :
    ∃ (V : Opens X), V ≤ U ∧ p ∈ V ∧
      ∀ t : Sec M U, ComplexStalk.germ c M hp t ∈ spanOf c s p →
        ∀ (x : X) (hx : x ∈ U), x ∈ V →
          ComplexStalk.germ c M hx t ∈ spanOf c s x := by
  let w := Presentation.project s
  have h := cokernel_coherent w tuples_finite hM
  obtain ⟨V,i,hv,k⟩ := thick_sections D c a h hp
  refine ⟨V,i,hv,fun t ht x hx hy => (cokernel_zero c s hx t).mp ?_⟩
  rw [← ComplexStalk.at_res c i hy,
    k _ ((cokernel_zero c s hp t).mpr ht),ComplexStalk.at_zero]

theorem spread (s : T → Sec M ⊤) (v : I → Sec M ⊤) (p : X)
    (h : spanOf c s p ≤ spanOf c v p) :
    ∀ᶠ x in 𝓝 p, spanOf c s x ≤ spanOf c v x := by
  obtain ⟨V,i,hv,k⟩ := membership D c a hM v (show p ∈ (⊤ : Opens X) from trivial)
  filter_upwards [V.isOpen.mem_nhds hv] with x hx
  let _ := structureAt c M x
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact k (s t) (h (family_mem c s trivial t)) x trivial hx

theorem locally_finite (s : T → Sec M ⊤) (p : X) :
    ∃ F : Finset T, ∀ᶠ x in 𝓝 p, spanOf c s x = spanOf c (fun j : F => s j.val) x := by
  obtain ⟨F,h⟩ := finite_at D c a hM s (show p ∈ (⊤ : Opens X) from trivial)
  refine ⟨F,?_⟩
  filter_upwards [spread D c a hM s (fun j : F => s j.val) p h.le] with x hx
  let _ := structureAt c M x
  exact le_antisymm hx (Submodule.span_mono (range_comp_subset_range Subtype.val
    (germs c s (show x ∈ (⊤ : Opens X) from trivial))))
end Oka.Grauert.Uniformity
