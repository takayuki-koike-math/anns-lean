module

public import ANNS.ChapterIII.MarkedDropJoint

/-! # ANNS III.2.71–72. Successive smooth slices and powers in the coefficient ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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

theorem FiniteIdeal.coefficient_contains (g : IsComplexManifold R)
    (e : M ^ (n+1) ≤ A) : M ^ factorial (n+1) ≤ A.coefficient g n := by
  cases n with
  | zero => exact e
  | succ n =>
    rw [FiniteIdeal.coefficient,FiniteIdeal.mix,factorial_succ (n+1),pow_mul]
    exact le_sup_of_le_left (FiniteIdeal.pow_le e _)

theorem FiniteIdeal.trace_contains (g : IsComplexManifold R) (π : T ⟶ R)
    (e : M ^ (n+1) ≤ A) :
    (M.pull π) ^ factorial (n+1) ≤ (A.coefficient g n).pull π := by
  rw [← FiniteIdeal.pull_pow]
  exact FiniteIdeal.pull_le π (FiniteIdeal.coefficient_contains g e)

/-- Each next equation defines a smooth hypersurface on the preceding
intersection. Empty intersections and empty hypersurfaces are allowed. -/
inductive SmoothFlag : {R : LocRingSpC} → List (FiniteIdeal R) → Prop
  | nil {R : LocRingSpC} : SmoothFlag (R := R) []
  | cons {R : LocRingSpC} {M : FiniteIdeal R} {F : List (FiniteIdeal R)}
      (w : SimpleEquation M)
      (u : SmoothFlag (F.map (fun N => N.pull M.ideal.inclusionMap))) :
      SmoothFlag (M :: F)

theorem SmoothFlag.first (u : SmoothFlag (M :: F)) : SimpleEquation M := by
  cases u with
  | cons w _ => exact w

theorem SmoothFlag.tail (u : SmoothFlag (M :: F)) :
    SmoothFlag (F.map (fun N => N.pull M.ideal.inclusionMap)) := by
  cases u with
  | cons _ v => exact v

theorem SmoothFlag.of_powers (p : ResolvesMarks d) (u : SmoothFlag F)
    (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ ↑(d+F.length))
    (hc : IsCompact K) (hn : 0 < n) (v : F ≠ []) (a : ∀ M ∈ F, M ^ n ≤ A) :
    Drops A n K := by
  induction u generalizing n with
  | nil => exact (v rfl).elim
  | @cons R M F w u ih =>
    obtain ⟨m,rfl⟩ : ∃ l, n = l+1 := ⟨n-1,by omega⟩
    have b := CoefficientTransform.start (w.contact_of_power g (a M List.mem_cons_self))
    by_cases h : F = []
    · subst F
      exact b.induction_step p hd hc
    apply b.drops
    refine ih b.space ?_ (M.ideal.presentation.closed.isProperMap.isCompact_preimage hc)
      (factorial_pos _) ?_ ?_
    · rw [List.length_map]
      exact w.dim_le g hd
    · simpa using h
    intro N hN
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hN
    exact FiniteIdeal.trace_contains g _ (a P (List.mem_cons_of_mem _ hP))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
