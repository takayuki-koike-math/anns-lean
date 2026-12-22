module

public import ANNS.ChapterIII.LocalSiuPotential
public import ANNS.ChapterIII.HorizontalVanishes

/-! # ANNS III.2.103. Tests on an arbitrarily small open set determine the potential class at its points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Siu

open Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Weil (Component)
open ManifoldExteriorDerivative Atlas.Potential
open Integration.DivisorCurrent (Family Terms)
open scoped Manifold

open Plurisubharmonic Integration.Lelong

def Agrees (T V : Current h a C K) (U : Opens R.space) : Prop :=
  ∀ f : FormTest h a C K,(∀ x ∉ U,field h a C f.val x = 0) → T f = V f

variable {h a C K} {U₀ V₀ W₀ : Current h a C K} {S S' : Global h.chart.atlas}

def RepresentsOn (T : Current h a C K) (P : Data h.chart.atlas) : Prop :=
  ∀ x,Displays h a C K T x (region ⟨n,a.coord x⟩ (P.domain x))
    (P.function x ∘ (a.coord x).symm)

theorem same_of_agrees {P Q : Data h.chart.atlas}
    (hp : RepresentsOn U₀ P) (hq : RepresentsOn V₀ Q)
    (he : Agrees h a C K U₀ V₀ U) (hx : x ∈ U) :
    SameAt h.chart.atlas x (P.function x) (Q.function x) := by
  let W := (P.domain x ⊓ Q.domain x) ⊓ U
  have hw : x ∈ W := ⟨⟨P.center _,Q.center _⟩,hx⟩
  have hi : W ≤ P.domain x := inf_le_left.trans inf_le_left
  have hj : W ≤ Q.domain x := inf_le_left.trans inf_le_right
  let d : Chart R.space := ⟨n,a.coord x⟩
  apply of_equal_chart ((P.valid x).mono hi) ((Q.valid x).mono hj) (a.admitted x) _ hw (a.mem x)
  apply ((hp x).mono (region_le d hi)).equal ((hq x).mono (region_le d hj))
  intro β φ g hg
  exact he g (fun y hy ↦ Horizontal.off_region (U := W) (φ := φ) hg (fun h' ↦ hy h'.2))

theorem Represents.unique (hp : Represents h a C K U₀ S)
    (hq : Represents h a C K U₀ S') : S = S' := by
  obtain ⟨P,rfl,hp⟩ := hp
  obtain ⟨Q,rfl,hq⟩ := hq
  exact global_eq.mpr fun x ↦ same_of_agrees (U₀ := U₀) (V₀ := U₀) (P := P) (Q := Q)
    (U := ⊤) hp hq (fun _ _ ↦ rfl) (show x ∈ (⊤ : Opens R.space) from trivial)

theorem Represents.number_eq (hp : Represents h a C K U₀ S)
    (hq : Represents h a C K V₀ S') (he : Agrees h a C K U₀ V₀ U) (hx : x ∈ U) :
    currentNumber S x = currentNumber S' x := by
  obtain ⟨P,rfl,hp⟩ := hp
  obtain ⟨Q,rfl,hq⟩ := hq
  rw [P.lelong_eq x (P.center x),Q.lelong_eq x (Q.center x)]
  exact congrArg (2 * Real.pi * ·)
    (Atlas.lelong_shift (same_of_agrees (P := P) (Q := Q) hp hq he hx))

end Siu

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
