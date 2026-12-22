module

public import ANNS.ChapterIII.MarkedFlagStratum

/-! # ANNS III.2.71–72. Every ordered subfamily of distinct normal crossing labels gives a smooth flag -/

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

def idealOf (v : Boundary ℱ) (i : ι) : FiniteIdeal R :=
  ⟨vanishing R (ℱ i),finite_vanishing v.space (v.analytic i)⟩

theorem support (v : Boundary ℱ) (i : ι) : (idealOf v i).ideal.support = ℱ i :=
  support_vanishing (v.analytic i)

theorem simple (v : Boundary ℱ) (i : ι) : SimpleEquation (idealOf v i) := by
  apply (simple_iff v.manifold).mpr
  rw [support]
  exact ⟨(v.one i).1,(v.one i).2,rfl⟩

theorem support_list (v : Boundary ℱ) (L₀ : List ι) :
    meetSet (L₀.map (idealOf v)) = stratum ℱ L₀.toFinset := by
  ext x
  simp only [meetSet,stratum,mem_ofPred_eq,List.forall_mem_map,support,List.mem_toFinset]

theorem sum_list (v : Boundary ℱ) (L₀ : List ι) (x : R.space) :
    meetSum (L₀.map (idealOf v)) x =
      ⨆ i : L₀.toFinset, (vanishing R (ℱ i.val)).atPoint x := by
  apply le_antisymm
  · apply iSup₂_le
    intro M h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact le_iSup (fun j : L₀.toFinset => (vanishing R (ℱ j.val)).atPoint x)
      ⟨i,List.mem_toFinset.mpr hi⟩
  apply iSup_le
  intro i
  exact le_iSup₂_of_le (idealOf v i.val)
    (List.mem_map_of_mem (List.mem_toFinset.mp i.property)) le_rfl

theorem regular (v : Boundary ℱ) (l : L₀.Nodup) (e : L₀ ≠ []) :
    RegularIntersection (L₀.map (idealOf v)) := by
  have hc : L₀.toFinset.Nonempty := by
    cases L₀ with
    | nil => exact (e rfl).elim
    | cons i l => exact ⟨i,List.mem_toFinset.mpr List.mem_cons_self⟩
  have t := v.regular hc
  constructor
  · rw [support_list]
    exact t.1
  · rw [support_list,List.length_map,← List.toFinset_card_of_nodup l]
    exact t.2
  intro x hx
  rw [support_list] at hx ⊢
  rw [sum_list]
  exact stratum_ideal v hx

theorem flag (v : Boundary ℱ) (l : L₀.Nodup) :
    SmoothFlag (L₀.map (idealOf v)) := by
  apply SmoothFlag.of_prefixes v.manifold
  intro k hk
  rw [← List.map_take]
  rw [List.length_map] at hk
  apply regular v l.take
  intro h
  have e := congrArg List.length h
  rw [List.length_take,List.length_nil] at e
  omega

end Labels

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
