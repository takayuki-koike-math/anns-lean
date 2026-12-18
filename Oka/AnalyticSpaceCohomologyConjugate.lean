module

public import Oka.AnalyticSpaceCohomologyPoint

/-! Transport a morphism on the reduced point to complex vector spaces and test all three properties without choosing bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily


namespace Cohomology
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
variable {P Q : SheafOfModules.{0} pt.R} (p : pt) (u : P ⟶ Q)
variable (i : A ≃ₗ[ℂ] G pt.scalars P p) (t : G pt.scalars Q p ≃ₗ[ℂ] B)

def transport : A →ₗ[ℂ] B :=
  t.toLinearMap.comp ((morph pt.scalars p u).comp i.toLinearMap)

theorem transport_formula (x : A) (z : G pt.scalars P p) (y : G pt.scalars Q p)
    (e : i x = z) (d : y = morph pt.scalars p u z) :
    transport p u i t x = t y := by
  change t (morph pt.scalars p u (i x)) = _
  rw [e,d]

theorem transport_onto :
    Function.Surjective (transport p u i t) ↔ Epi u := by
  rw [BaseChange.point_epic _ p]
  let b := morph pt.scalars p u
  change Function.Surjective (t ∘ b ∘ i) ↔ Function.Surjective b
  constructor
  · intro h z
    obtain ⟨x,e⟩ := h (t z)
    exact ⟨i x,t.injective e⟩
  exact fun h => t.surjective.comp (h.comp i.surjective)

theorem transport_injective :
    Function.Injective (transport p u i t) ↔ Mono u := by
  rw [BaseChange.point_monic _ p]
  let b := morph pt.scalars p u
  change Function.Injective (t ∘ b ∘ i) ↔ Function.Injective b
  constructor
  · intro h x z e
    obtain ⟨x,rfl⟩ := i.surjective x
    obtain ⟨z,rfl⟩ := i.surjective z
    exact congrArg i (h (congrArg t e))
  exact fun h => t.injective.comp (h.comp i.injective)

theorem transport_bijective :
    Function.Bijective (transport p u i t) ↔ IsIso u := by
  rw [Function.Bijective,transport_onto,transport_injective]
  exact ⟨fun ⟨_,_⟩ => isIso_of_mono_of_epi _,fun _ => ⟨inferInstance,inferInstance⟩⟩
end Cohomology
end Oka.Grauert.AnalyticSpace
