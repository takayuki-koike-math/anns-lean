module

public import ANNS.ChapterIII.MarkedContactPower

/-! # ANNS III.2.71–72. A flag of contact equations leaving at most one free coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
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

theorem SmoothFlag.termination (v : SmoothFlag F) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ ↑(1+F.length)) (e : F ≠ [])
    (h : ∀ M ∈ F, ContactCondition g A n M) :
    MaximalOrder A.ideal (n+1) ∧ FullTermination A (n+1) := by
  induction v generalizing n with
  | nil => exact (e rfl).elim
  | @cons R M F w t ih =>
    have a := (h M List.mem_cons_self).contact w
    have c := CoefficientTransform.start a
    refine ⟨a.maximal_succ,?_⟩
    by_cases z : F = []
    · subst F
      exact FullTermination.surface g (by simpa using hd) (Nat.succ_pos _) a.maximal_succ
    obtain ⟨l,hl⟩ : ∃ l, factorial (n+1) = l+1 :=
      ⟨factorial (n+1)-1,by have := factorial_pos (n+1); omega⟩
    have v : ∀ y, localDim M.ideal.object y ≤
        ↑(1+(F.map (fun N => N.pull M.ideal.inclusionMap)).length) := by
      rw [List.length_map]
      apply w.dim_le g
      simpa only [List.length_cons,Nat.add_assoc] using hd
    have j : (F.map (fun N => N.pull M.ideal.inclusionMap)) ≠ [] := by simpa using z
    have b : ∀ N ∈ F.map (fun N => N.pull M.ideal.inclusionMap),
        ContactCondition c.space ((A.coefficient g n).pull M.ideal.inclusionMap) l N := by
      intro N hN
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hN
      right
      rw [← hl]
      exact (h P (List.mem_cons_of_mem _ hP)).trace _
    obtain ⟨p,d⟩ := ih c.space v j b
    apply c.full_termination (p.dense c.space (FiniteIdeal.finite _))
    rwa [hl]

theorem SmoothFlag.derivative_termination (v : SmoothFlag F) (g : IsComplexManifold R)
    (hd : ∀ x, localDim R x ≤ ↑(1+F.length)) (e : F ≠ [])
    (h : ∀ M ∈ F, M ≤ A.derived g n) :
    FullTermination A (n+1) :=
  (v.termination g hd e (fun M u => Or.inl (h M u))).2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
