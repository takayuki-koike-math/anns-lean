module

public import ANNS.ChapterIII.MarkedThresholdResolveMonomial

/-! # ANNS III.2.71–72. Resolving on a neighbourhood using arbitrary intermediate open immersions -/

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
variable {K : Set R.space} {B : FiniteIdeal T} {r : Route π k}
variable {j : S ⟶ R} {q : L ⟶ S} {W : Set R.space}
variable {s : Route ρ d} {A' : FiniteIdeal R} {B' : FiniteIdeal T}
open OpenRestriction

def Near (h : Boundary D) (A : FiniteIdeal R) (m : ℕ) (K : Set R.space) : Prop :=
  ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
    Resolves (h.restrict (inclusion R U)) (A.pull (inclusion R U)) m univ k

theorem Resolves.near (a : Resolves h A m K k) : Near h A m K := by
  obtain ⟨U,v,t⟩ := a.on_open
  exact ⟨U,k,v,t⟩

theorem Resolves.over (a : Resolves h A m univ k) (K : Set R.space) : Near h A m K :=
  (a.mono (subset_univ K)).near

theorem Resolves.smaller (i : T ⟶ R) (j : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (a : Resolves (h.restrict i) (A.pull i) m univ k)
    (u : range j.val.base ⊆ range i.val.base) :
    Resolves (h.restrict j) (A.pull j) m univ k := by
  obtain ⟨b,hb,e⟩ := sub_open _ _ u
  subst j
  have t := a.restrict b
  rw [preimage_univ] at t
  rw [FiniteIdeal.pull_comp]
  exact t

theorem Near.from_range (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (e : K ⊆ range j.val.base)
    (w : Resolves (h.restrict j) (A.pull j) m univ k) : Near h A m K :=
  ⟨OpenLift.image j,k,e,w.smaller (h := h) j (inclusion R (OpenLift.image j))
    (by rw [OpenLift.incl_range]; exact subset_rfl)⟩

theorem Near.descend (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val]
    (e : K ⊆ range j.val.base)
    (a : Near (h.restrict j) (A.pull j) m (j.val.base ⁻¹' K)) : Near h A m K := by
  obtain ⟨U,k,w,t⟩ := a
  let i := inclusion S U
  let _ := comp_open i j
  apply Near.from_range (k := k) (i ≫ j)
  · intro x hx
    obtain ⟨y,rfl⟩ := e hx
    exact ⟨⟨y,w hx⟩,rfl⟩
  rw [FiniteIdeal.pull_comp]
  exact t

theorem Near.mono (v : Near h A m K) (e : W ⊆ K) : Near h A m W := by
  obtain ⟨U,k,w,t⟩ := v
  exact ⟨U,k,e.trans w,t⟩


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
