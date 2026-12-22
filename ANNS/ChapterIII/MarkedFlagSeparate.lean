module

public import ANNS.ChapterIII.MarkedFlagLabels

/-! # ANNS III.2.71–72. Disjointness from the strict transforms of a chosen crossing stratum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

open Monomial

variable {ℱ : ι → Set R.space} {c : Finset ι} {L₀ : List ι}
attribute [local instance] Adapted.Form.immersion

namespace Labels

theorem flags (v : Boundary ℱ) (c : Finset ι) :
    SmoothFlag (c.toList.map (idealOf v)) :=
  flag v c.nodup_toList

theorem marked (v : Boundary ℱ) (A : FiniteIdeal R) (hc : c.Nonempty)
    (hd : ∀ x, localDim R x ≤ ↑(2+c.card)) (u : IsCompact K) (hn : 0 < n) :
    Separates A n (c.toList.map (idealOf v)) K := by
  apply (flags v c).separates v.manifold _ u hn
  · intro h
    obtain ⟨i,hi⟩ := hc
    have t : idealOf v i ∈ c.toList.map (idealOf v) :=
      List.mem_map_of_mem (Finset.mem_toList.mpr hi)
    rw [h] at t
    exact List.not_mem_nil t
  · rw [List.forall_mem_map]
    exact fun i _ => simple v i
  rwa [List.length_map,Finset.length_toList]

theorem separate (v : Boundary ℱ) (A : FiniteIdeal R) (hc : c.Nonempty)
    (hd : ∀ x, localDim R x ≤ ↑(2+c.card)) (u : IsCompact K) (hn : 0 < n) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
        let i := inclusion R U
        let W := i.val.base ⁻¹' (locus A.ideal n ∩ stratum ℱ c)
        r.Unrestricted ∧ r.Follow (A.pull i) n D ∧ IsComplexManifold T ∧ Steps π W k ∧
          Over π W ∧ (∀ l ∈ c, ∃ N, r.Follow ((idealOf v l).pull i) 1 N ∧
            SimpleEquation N ∧ r.strictImage (i.val.base ⁻¹' ℱ l) = N.ideal.support) ∧
          Disjoint (locus D.ideal n)
            (stratum (fun l => r.strictImage (i.val.base ⁻¹' ℱ l)) c) := by
  have h := marked v A hc hd u hn
  unfold Separates at h
  simp only [List.forall_mem_map,Finset.mem_toList,support] at h
  exact h

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
