module

public import ANNS.ChapterIII.InwardDisc

/-! # ANNS §2.10. The Levi criterion for a two-sided chart with a specified interior side -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Real Comparison
variable {z w : ℂ} {g : ℂ → ℂ} {r ε : ℝ} {x p : H n}
variable {F L D : ℂ → H n}
open InnerProductSpace Hypersurface Defining Levi Jet
open scoped Laplacian ComplexOrder ComplexConjugate
variable {ρ σ : H n → ℝ} {u : H n}

theorem Side.contact_of_negative (h : Side Ω ρ x) (j : ¬Semipositive ρ x) :
    ∃ F : ℂ → H n, F 0 = x ∧ Contact Ω 0 F := by
  obtain ⟨F,ε,f,e,t,b⟩ := h.negative_disc j
  have a : Side Ω ρ (F 0) := by rw [e]; exact h
  exact ⟨F,e,a.contact f t (by simpa only [sub_zero] using b)⟩

theorem Side.semipositive_iff (h : Side Ω ρ x) :
    Semipositive ρ x ↔ ¬∃ F : ℂ → H n, F 0 = x ∧ Contact Ω 0 F := by
  refine ⟨?_,fun i => by_contra fun j => i (h.contact_of_negative j)⟩
  rintro k ⟨F,e,b⟩
  rw [← e] at h k
  exact b.not_semipositive h k

/-- A pointwise criterion independent of the choice of negative defining germ. -/
theorem Side.independent (h : Side Ω ρ x) (k : Side Ω σ x) :
    Semipositive ρ x ↔ Semipositive σ x :=
  h.semipositive_iff.trans k.semipositive_iff.symm

theorem Side.of_smooth (h : Defines (frontier (Ω : Set (H n))) ⊤ ρ x)
    (j : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) : Side Ω ρ x := by
  refine ⟨⟨h.mem,?_,h.zeroSet,h.regular⟩,j⟩
  filter_upwards [h.regularity] with y hy
  exact hy.of_le (by simp)

theorem Side.of_convex (h : Side Ω ρ x) (p : DomainConvex Ω) : Semipositive ρ x := by
  apply h.semipositive_iff.mpr
  rintro ⟨_,_,i⟩
  exact domain_iff_no_contact.mp p i

theorem LeviPseudoconvex.regular (h : LeviPseudoconvex Ω) : RegularBoundary Ω := by
  intro x hx
  obtain ⟨ρ,s,_⟩ := h x hx
  exact ⟨ρ,s⟩

theorem levi_iff : LeviPseudoconvex Ω ↔ RegularBoundary Ω ∧ DomainConvex Ω := by
  refine ⟨fun h => ⟨h.regular,h.convex⟩,?_⟩
  rintro ⟨r,h⟩ x hx
  obtain ⟨ρ,s⟩ := r x hx
  exact ⟨ρ,s,s.of_convex h⟩

theorem LeviPseudoconvex.strict_exhaustion (h : LeviPseudoconvex Ω) :
    StrictExhaustion Ω := domain_iff_strict.mp h.convex

theorem LeviPseudoconvex.holomorphy (h : LeviPseudoconvex Ω) :
    DomainOfHolomorphy Ω := h.convex.holomorphy

theorem LeviPseudoconvex.stein (h : LeviPseudoconvex Ω) :
    SteinSpace (model Ω) := domain_iff_stein.mp h.convex

end ANNS.ChapterIII.Cartan.Boundary

