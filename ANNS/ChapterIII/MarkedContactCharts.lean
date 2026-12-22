module

public import ANNS.ChapterIII.MarkedContactFlag

/-! # ANNS III.2.71–72. Local contact flags give a single sequence over any compact set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

/-- The number and the equations of the sections are allowed to depend on the chart. -/
def FlagAt (g : IsComplexManifold R) (A : FiniteIdeal R) (n : ℕ) (x : R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
    (F : List (FiniteIdeal T)), x ∈ range i.val.base ∧ F ≠ [] ∧ SmoothFlag F ∧
    (∀ y, localDim T y ≤ ↑(1+F.length)) ∧
    ∀ N ∈ F, ContactCondition (OpenRestriction.manifold i g) (A.pull i) n N

theorem FlagAt.result (v : FlagAt g A n x) :
    x ∉ locus A.ideal (n+1+1) ∧ FullAt A (n+1) x := by
  obtain ⟨T,i,hi,F,⟨y,rfl⟩,e,t,hd,u⟩ := v
  obtain ⟨a,h⟩ := t.termination _ hd e u
  refine ⟨?_,T,i,hi,⟨y,rfl⟩,h⟩
  have p := a y
  rwa [FiniteIdeal.locus_pull,mem_preimage] at p

theorem local_flags (g : IsComplexManifold R)
    (w : ∀ x ∈ locus A.ideal (n+1), FlagAt g A n x) :
    MaximalOrder A.ideal (n+1) ∧ FullTermination A (n+1) :=
  ⟨fun x hx => (w x (locus_anti A.ideal (Nat.le_succ _) hx)).result.1 hx,
    FullTermination.of_local g fun x hx => (w x hx).result.2⟩

theorem full_flags (g : IsComplexManifold R)
    (w : ∀ x ∈ locus A.ideal (n+1), FlagAt g A n x) (hc : IsCompact K) :
    ∃ k, ClearsFull A (n+1) K k := by
  obtain ⟨a,v⟩ := local_flags g w
  exact v.realize g (Nat.succ_pos _) (a.dense g A.finite) hc

theorem FullTermination.lower (v : FullTermination A (n+1)) (g : IsComplexManifold R)
    (a : MaximalOrder A.ideal (n+1)) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
        r.Unrestricted ∧ r.FullCentres (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨k,c⟩ := v.realize g (Nat.succ_pos _) (a.dense g A.finite) hc
  obtain ⟨U,hU,p⟩ := c.on_open g
  let i := inclusion R U
  have b : MaximalOrder (A.pull i).ideal (n+1) := a.pull i
  have g' : IsComplexManifold (R.restrict U) := OpenRestriction.manifold i g
  obtain ⟨T,π,r,D,t,f,s,h,u,z⟩ := ClearsFull.lower (A := A.pull i) (n := n) g' b p
  refine ⟨U,hU,T,π,k,r,D,t,f,?_,?_,u,z⟩
  · rw [← A.locus_pull (inclusion R U)]
    exact s
  rw [← A.locus_pull (inclusion R U)]
  exact h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
