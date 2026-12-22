module

public import ANNS.ChapterIII.PlaneCurveExercise
public import ANNS.ChapterIII.ReducedPrimePull

/-! # ANNS Exercise III.3. A local Jacobian test for both hypotheses of the genus formula -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

open Atlas Adjunction KodairaEmbedding
theorem grad_squarefree {x : X} {U : Opens X} {g : X → ℂ} (hx : x ∈ U) (r : A.Ring U)
    (hg : A.Good g x) (he : ∀ z : U,r.val z = g z) (hn : nativeGrad A x g ≠ 0) :
    Squarefree (germAt A.object hx r) := by
  intro y hy
  by_contra hu
  have h : y ∈ maximal A x := hu
  have h₂ : germAt A.object hx r ∈ maximal A x ^ 2 := by
    rw [sq]
    exact Ideal.mem_of_dvd _ hy (Ideal.mul_mem_mul h h)
  apply hn
  ext v
  have hz := RingHom.mem_ker.mp (first_square (tangentCurve A x v) h₂)
  rw [← jet_value v hx r hg he,hz]
  rfl

namespace Equation
variable (f : Equation d)

def Jacobian : Prop := ∀ x ∈ f.locus,∃ i,x ∈ windows i ∧ nativeGrad (X:=ambient) (standard 2) x (f.coeff i) ≠ 0

theorem reduced_of_jacobian (h : f.Jacobian) : Intersection.Reduced f.weil := by
  intro P
  rw [weil,divisor,Cartier.toWeil_family]
  let hf := Cartier.ne_of_regular f.regular
  intro hp
  apply amount_one_of_squarefree manifold hf _ P ((amount_component manifold hf P).mp hp)
  intro x hx
  obtain ⟨i,hi,hu⟩ := h x hx
  intro y hy
  exact grad_squarefree (X:=ambient) (A:=standard 2) hi (f.localValue i) (f.coeff_good hi)
    (fun _ => rfl) hu y (hy.trans (f.germ_assoc (i:=i) ⟨x,hi⟩).dvd)

theorem independent_at (h : f.Jacobian) (p : f.locus) :
    IndependentEquations (standard 2) p 1 := by
  obtain ⟨i,hi,hu⟩ := h p.val p.property
  apply independent (X:=ambient) (A:=standard 2) (pureStd 2) (f.coeff i) (f.coeff_good hi)
    (regular_grad (X:=ambient) (A:=standard 2) (pureStd 2) hu)
  exact ((windows i).isOpen.eventually_mem hi).mono fun _ h => f.mem_iff h

theorem nonsingular_of_jacobian (h : f.Jacobian) : f.Nonsingular := by
  let j : IsSubmanifold (standard 2) f.locus :=
    definition_2_7.mpr ⟨f.compact.isClosed,fun p => ⟨1,f.independent_at h p⟩⟩
  have b : j.atlas.Pure 1 := by
    apply j.pure_iff.mpr
    intro p
    obtain ⟨m,hm,hf⟩ := (f.independent_at h p).frame
    change 2 = m + 1 at hm
    exact ⟨1,(show m = 1 by omega) ▸ hf⟩
  exact fun _ hx => SmoothLocus.regularPart_iff.mpr ⟨1,Adjunction.curve_at (X:=ambient) j b hx⟩


end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
