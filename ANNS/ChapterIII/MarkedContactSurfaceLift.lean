module

public import ANNS.ChapterIII.MarkedGlobalContactResolution
public import ANNS.ChapterIII.MarkedContactFlag

/-! # ANNS III.2.71–72. Lift an adapted solution from a contact hypersurface with no initial labels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

theorem CoefficientTransform.lift_empty (c : CoefficientTransform A n M C)
    (u : AdaptedResolution ∅ (C.pull M.ideal.inclusionMap) (factorial (n+1))
      (M.ideal.inclusionMap.val.base ⁻¹' K)) :
    AdaptedResolution M.ideal.support A (n+1) K := by
  have e : selected (fun _ : Empty => (∅ : Set R.space)) Finset.univ = ∅ := by
    ext x; simp [selected]
  have b := c.equation.as_boundary c.manifold
  have v := c.lift_adapted (K := K) b
  rw [e,preimage_empty,union_empty] at v
  exact v u

theorem contact_trace_flag (g : IsComplexManifold R) (w : SimpleEquation M)
    (h : ∀ N ∈ M :: F, ContactCondition g A n N)
    (hd : ∀ x, localDim R x ≤ ↑(2+(M::F).length)) :
    ∃ l, factorial (n+1) = l+1 ∧
      (∀ y, localDim M.ideal.object y ≤
        ↑(2+(F.map (fun N => N.pull M.ideal.inclusionMap)).length)) ∧
      ∀ N ∈ F.map (fun N => N.pull M.ideal.inclusionMap),
        ContactCondition (w.manifold g)
          ((A.coefficient g n).pull M.ideal.inclusionMap) l N := by
    let l := factorial (n+1)-1
    have hl : factorial (n+1) = l+1 := by
      have := factorial_pos (n+1)
      dsimp [l]
      omega
    refine ⟨l,hl,?_,?_⟩
    · rw [List.length_map]
      apply w.dim_le g
      simpa only [List.length_cons,Nat.add_assoc] using hd
    intro N hN
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hN
    right
    rw [← hl]
    exact (h P (List.mem_cons_of_mem _ hP)).trace _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
