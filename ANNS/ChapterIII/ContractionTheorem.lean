module

public import ANNS.ChapterIII.ContractionComponents

/-! # ANNS III.2.181–184, 188. Maximal compact analytic set, contraction and the sublevel map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {f : R ⟶ T} (h : IsComplexSpace R)

/-- The set described intrinsically in the last assertion of III.2.183. -/
def compactLocus (R : LocRingSpC) : Set R.space :=
  ⋃₀ {Z : Set R.space | IsCompact Z ∧ AnalyticSubset R Z ∧ Components.Irreducible R Z ∧
      0 < Dimension.dim (vanishing R Z).object}

namespace IsContraction
variable (p : IsContraction f)
include h p

theorem locus : compactLocus R = exceptional f := (p.maximal h).symm

theorem image : f.val.base '' exceptional f = exceptionalValues f :=
  image_preimage_eq _ (p.toIsReduction.onto h)

theorem reduced_structure : IsComplexSpace (vanishing R (exceptional f)).object ∧
    Reduced (vanishing R (exceptional f)).object := by
  have d := Reduction.canonical h (p.analytic h)
  exact ⟨d.2.1,d.2.2.1⟩

theorem fibre_values (x : R.space) :
    IsConnected (equalValues R x) ∧ f.val.base ⁻¹' {f.val.base x} = equalValues R x :=
  ⟨(p.toIsReduction.fibre x) ▸ p.toIsReduction.connected h (f.val.base x),
    p.toIsReduction.fibre x⟩

end IsContraction

/-- The single input not constructed here from a smooth strongly 1-convex
    exhaustion is the global degree one finiteness cited in III.2.181. -/
theorem contraction (a : IsComplexManifold R) (d : FiniteDegree R 1) :
    ∃ (T : LocRingSpC) (f : R ⟶ T) (p : IsContraction f),
      Function.Surjective f.val.base ∧ (∀ y, IsConnected (f.val.base ⁻¹' {y})) ∧
      IsCompact (exceptional f) ∧ AnalyticSubset R (exceptional f) ∧
      IsComplexSpace (vanishing R (exceptional f)).object ∧
      Reduced (vanishing R (exceptional f)).object ∧
      (∀ Z ∈ Components.components R (exceptional f), 0 < Dimension.dim (vanishing R Z).object) ∧
      (∀ x ∈ exceptional f, connectedComponentIn (exceptional f) x =
        f.val.base ⁻¹' {f.val.base x}) ∧
      exceptional f = compactLocus R ∧
      ∃ e : R.restrict p.exterior ≅ T.restrict p.ordinary,
        e.hom ≫ LocRingSpC.inclusion T p.ordinary = LocRingSpC.inclusion R p.exterior ≫ f := by
  let k := example_2_31_i a
  obtain ⟨T,f,p⟩ := contract a d
  exact ⟨T,f,p,p.toIsReduction.onto k,p.toIsReduction.connected k,p.compact,p.analytic k,
    (p.reduced_structure k).1,(p.reduced_structure k).2,fun _ => p.component_positive k,
    fun _ => p.connected_component k,(p.locus k).symm,p.outside k⟩

def sublevel {D : Type} [TopologicalSpace D] {φ : D → ℝ} (c : Continuous φ)
    (ε : ℝ) : Opens D := ⟨{x | φ x < ε},isOpen_lt c continuous_const⟩

/-- Apply (223) on the *given* sublevel. No regularity beyond continuity
    is needed once degree one finiteness on this sublevel is available. -/
theorem rossi_sublevel (a : IsComplexManifold R) (p : IsContraction f)
    {φ : R.space → ℝ} (c : Continuous φ) (z : ∀ x ∈ exceptional f, φ x = 0)
    {ε : ℝ} (t : 0 < ε) (d : FiniteDegree (R.restrict (sublevel c ε)) 1)
    {M : SheafOfModules.{0} (structureSheaf (R.restrict (sublevel c ε)))} (m : Coherent M)
    {q : ℕ} (hq : 0 < q) :
    ∃ N : ℕ, 0 < N ∧ ∀ μ ≥ N, Function.Injective
      (Rossi.restriction (open_complex (example_2_31_i a) (sublevel c ε))
        (Subtype.val ⁻¹' exceptional f) M μ q) := by
  apply p.rossi (example_2_31_i a) (Components.manifold_reduced a) _ d m hq
  intro x hx
  change φ x < ε
  rwa [z x hx]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
