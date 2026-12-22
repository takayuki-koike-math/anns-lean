module

public import ANNS.ChapterIII.MarkedThresholdTransform

/-! # ANNS III.2.71–72. Keeping all previously accumulated monomial factors through a sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {F : σ → Set T.space} [Fintype σ]
variable {τ : Type} {G : τ → Set S.space} [Fintype τ]
    {h : Boundary D} {f : Boundary F} {g : Boundary G}

theorem simple (h : Boundary D) (u : ι → ℕ) : Simple R (single h u).ideal.support := by
  have v : Principal (faces D) (fun _ : Unit => u) :=
    fun _ _ => ⟨(),fun _ _ _ => le_rfl⟩
  exact ((h.presentation (fun _ : Unit => u)).finish h (single h u).finite v).2

def Preserves (π : T ⟶ R) (h : Boundary D) (f : Boundary F) : Prop :=
  ∀ u, ∃ v, (single h u).pull π = single f v

theorem Preserves.id (h : Boundary D) : Preserves (𝟙 R) h h :=
  fun u => ⟨u,(single h u).pull_id⟩

theorem Preserves.comp (a : Preserves π h f) (b : Preserves ρ f g) :
    Preserves (ρ ≫ π) h g := by
  intro u
  obtain ⟨v,hv⟩ := a u
  obtain ⟨w,hw⟩ := b v
  exact ⟨w,by rw [FiniteIdeal.pull_comp,hv,hw]⟩

theorem Preserves.chart (h : Boundary D) (π : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion π.val] : Preserves π h (h.restrict π) :=
  fun u => ⟨u,restricted h u π⟩

theorem pull_single (h : Boundary D) (hc : C.Nonempty)
    (b : Stage π (stratum D C)) (u : ι → ℕ) :
    (single h u).pull π = single (h.up hc b) (Monomial.raise C u) := by
  apply FiniteIdeal.ext
  intro y
  rw [FiniteIdeal.pull_at,stalk,stalk]
  exact h.pull_term hc b y u

theorem Preserves.stratum_step (h : Boundary D) (hc : C.Nonempty)
    (b : Stage π (stratum D C)) : Preserves π h (h.up hc b) :=
  fun u => ⟨_,pull_single h hc b u⟩

theorem Preserves.simple (e : Preserves π h f) (u : ι → ℕ) :
    Simple T (π.val.base ⁻¹' (single h u).ideal.support) := by
  obtain ⟨v,hv⟩ := e u
  rw [← extend_support,show extendIdeal π (single h u).ideal = (single f v).ideal from
    congrArg FiniteIdeal.ideal hv]
  exact Threshold.simple f v

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
