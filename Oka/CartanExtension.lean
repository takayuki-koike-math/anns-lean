module

public import Oka.Hypersurface

/-! Passing from cohomology to extension on the same open domain.
The function and section interface is adapted from the Ueda Round 84 snapshot,
MinimalStrategyCore and Background.AnalyticFunctionRealization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open AnalyticSheaf

section
variable {X : Type} [TopologicalSpace X] (E : Type) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X]

def LocallyHolomorphicOnSubset (S : Set X) (a : X → ℂ) : Prop :=
  ∀ x ∈ S, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ f : X → ℂ,
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f W ∧ EqOn f a (S ∩ W)

variable {E}

theorem exists_subsetSection (D : Opens X) (Z : Set D) (hZ : IsClosed Z)
    (f : X → ℂ) (hf : LocallyHolomorphicOnSubset E (ambientSubset D Z) f) :
    ∃ t : Section (E := E) D Z ⊤, ∀ p : D, ∀ hp : p ∈ Z, t.val ⟨p, mem_univ _⟩ ⟨hp⟩ = f p := by
  let t : ∀ p : (⊤ : Opens D), Fibre D Z p.val := fun p _ => f p.val
  have ht : (localPredicate (E := E) D Z).pred t := by
    intro p
    by_cases hpZ : p.val ∈ Z
    · obtain ⟨W, hW, hpW, g, hg, he⟩ := hf p.val ⟨p.val, hpZ, rfl⟩
      let V : Opens D := ⟨Subtype.val ⁻¹' W, hW.preimage continuous_subtypeVal⟩
      let A : Representative (E := E) D V := ⟨W, hW, fun q => q.property, g, hg⟩
      refine ⟨V, hpW, homOfLE le_top, A, ?_⟩
      funext q hqZ
      exact he ⟨⟨q.val, hqZ.down, rfl⟩, q.property⟩
    · let V : Opens D := ⟨Zᶜ, hZ.isOpen_compl⟩
      refine ⟨V, hpZ, homOfLE le_top,
        Conormal.ScalarRepresentative.const (E := E) (D : Set X) V 0, ?_⟩
      funext q hqZ
      exact (q.property hqZ.down).elim
  exact ⟨⟨t, ht⟩, fun _ _ => rfl⟩

theorem global_extension_of_restriction_surjective (D : Opens X) (Z : Set D) (hZ : IsClosed Z)
    (hsurj : Function.Surjective (toSubset (E := E) D Z ⊤))
    (f : X → ℂ) (hf : LocallyHolomorphicOnSubset E (ambientSubset D Z) f) :
    ∃ F : X → ℂ, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ F D ∧ EqOn F f (ambientSubset D Z) := by
  obtain ⟨t, ht⟩ := exists_subsetSection D Z hZ f hf
  obtain ⟨s, hs⟩ := hsurj t
  refine ⟨functionOfSection D ⊤ s, ?_, ?_⟩
  · simpa only [ambientOpen_top] using functionOfSection_holomorphic D ⊤ s
  · rintro x ⟨p, hp, rfl⟩
    rw [functionOfSection_at D ⊤ s ⟨p, mem_univ _⟩]
    exact (congrFun (congrFun (congrArg Subtype.val hs) ⟨p, mem_univ _⟩) ⟨hp⟩).trans (ht p hp)


end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}
variable {Z : Set D} {f g : V → ℂ}

omit [FiniteDimensional ℂ V] in
theorem restriction_surjective (h : Subsingleton ((I D Z).H 1)) :
    Function.Surjective (toSubset (E := V) D Z ⊤) :=
  lift_of_vanish (restrictionComplex_shortExact (E := V) D Z) h

theorem extension_of_vanishing (hZ : IsClosed Z) (h : Subsingleton ((I D Z).H 1))
    (hf : LocallyHolomorphicOnSubset V (ambientSubset D Z) f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f (ambientSubset D Z) := by
  obtain ⟨u,hu,he⟩ := global_extension_of_restriction_surjective D Z hZ
    (restriction_surjective h) f hf
  exact ⟨u,(holomorphic_iff_analytic D.isOpen).mp hu,he⟩

theorem hypersurface_extension (E : Exhaustion R D) (hZ : IsClosed Z)
    (h : Hypersurface D (ambientSubset D Z))
    (hf : LocallyHolomorphicOnSubset V (ambientSubset D Z) f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f (ambientSubset D Z) :=
  extension_of_vanishing hZ (hypersurface_vanishing E Z h 0) hf

theorem zeros_extension (E : Exhaustion R D) (hc : IsPreconnected (D : Set V))
    (hg : AnalyticOnNhd ℂ g D) (hf : LocallyHolomorphicOnSubset V {x | x ∈ D ∧ g x = 0} f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f {x | x ∈ D ∧ g x = 0} := by
  have hZ : IsClosed (zeros D g) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn) continuous_const
  rw [← ambient_zeros] at hf ⊢
  exact extension_of_vanishing hZ (zeros_vanishing E hc hg 0) hf

variable {ι : Type} [Fintype ι] {c : ι → ℂ} {r : ι → ℝ}

theorem polydisc_extension {g f : (ι → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g (polydisc c r))
    (hf : LocallyHolomorphicOnSubset (ι → ℂ) {z | z ∈ polydisc c r ∧ g z = 0} f) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ F (polydisc c r) ∧
      EqOn F f {z | z ∈ polydisc c r ∧ g z = 0} :=
  zeros_extension (polyExhaustion _ _ _) (poly_convex _ _ _).isPreconnected hg hf

theorem entire_extension (hg : AnalyticOnNhd ℂ g univ)
    (hf : LocallyHolomorphicOnSubset V {z | g z = 0} f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F univ ∧ EqOn F f {z | g z = 0} := by
  have h : {x | x ∈ (⊤ : Opens V) ∧ g x = 0} = {z | g z = 0} := by ext; simp
  rw [← h] at hf ⊢
  exact zeros_extension (wholeExhaustion (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv)
    isPreconnected_univ hg hf

open Metric in
def planePolydisc (a b : ℝ) : Set (ℂ × ℂ) := ball 0 a ×ˢ ball 0 b

/-- The C01 / BG-001 input of the Ueda snapshot in its original function formulation. -/
def PolydiscSteinExtension : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (g f : ℂ × ℂ → ℂ),
    AnalyticOnNhd ℂ g (planePolydisc a b) →
    LocallyHolomorphicOnSubset (ℂ × ℂ)
      {z | z ∈ planePolydisc a b ∧ g z = 0} f →
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F (planePolydisc a b) ∧
      EqOn F f {z | z ∈ planePolydisc a b ∧ g z = 0}

theorem polydiscSteinExtension : PolydiscSteinExtension := by
  intro a b _ _ g f hg hf
  have he : (bidisc a b : Set (ℂ × ℂ)) = planePolydisc a b := bidisc_eq a b
  rw [← he] at hg hf ⊢
  exact zeros_extension (polyExhaustion twoAxes 0 ![a,b])
    (poly_convex _ _ _).isPreconnected hg hf

end Oka.Cartan
