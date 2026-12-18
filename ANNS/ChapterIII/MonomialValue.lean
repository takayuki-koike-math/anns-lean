module

public import ANNS.ChapterIII.CenteredPatch

/-! # ANNS III.2.57 and III.2.71. Evaluating the local unit and extending the exponents by zero. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

namespace GradientBridge

open Crossings Principal Along ANNS.ChapterIII ANNS.ChapterIII.Gradient

variable {F : H n → ℂ} {a : H n}

open LocalEquation

def fill (s : Finset (Fin n)) (d : Fin n → ℕ) (i : Fin n) : ℕ := if i ∈ s then d i else 0

theorem monomial_value (p q : D) (s : Finset (Fin n)) (d : Fin n → ℕ) :
    (model D).germValue q (globalGerm (model D) q (monomial p s d)) =
      Gradient.Monomial.value (fill s d) (q.val - p.val) := by
  rw [monomial,map_prod,map_prod,Gradient.Monomial.value]
  refine (Finset.prod_congr (s₂ := s) (g := fun j ↦ (q.val - p.val) j ^ fill s d j)
    rfl fun i hi ↦ ?_).trans (Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ ?_)
  · rw [map_pow,map_pow,coord_value_at]
    simp only [fill,ite_eq_left hi]
    rfl
  · simp [fill,hi]

variable {p : D} {W : Opens D}

def multiplier (p : D) (u : Sections (model D).space W) (z : H n) :=
  Euclidean.extend W u (z + p.val)

theorem unit_value (p : D) (q : W) (u : Sections (model D).space W) :
    multiplier p u (q.val.val - p.val) = (model D).value (U := W) q u := by
  rw [multiplier,sub_add_cancel]
  exact Euclidean.value q.property u

theorem unit_analytic (hp : p ∈ W) (u : (Sections (model D).space W)ˣ) :
    AnalyticAt ℂ (multiplier p u.val) 0 ∧ multiplier p u.val 0 ≠ 0 := by
  refine ⟨translated (Euclidean.analytic hp u.val),?_⟩
  have e := unit_value p (W := W) ⟨p,hp⟩ u.val
  change multiplier p u.val (p.val - p.val) = _ at e
  rw [sub_self] at e
  rw [e]
  exact (u.isUnit.map _).ne_zero

theorem evaluate {s : Finset (Fin n)} {d : Fin n → ℕ}
    {u : (Sections (model D).space W)ˣ} {t : Sections (model D).space ⊤}
    (h : cut (show W ≤ ⊤ from le_top) t = u.val * cut le_top (monomial p s d))
    (q : W) : (model D).germValue q.val (globalGerm (model D) q.val t) =
      multiplier p u.val (q.val.val - p.val) *
        Gradient.Monomial.value (fill s d) (q.val.val - p.val) := by
  have he := congrArg (germAt (model D) q.property) h
  rw [germ_cut,map_mul,germ_cut] at he
  rw [unit_value,← monomial_value]
  exact (congrArg ((model D).germValue q.val) he).trans (map_mul _ _ _)

end GradientBridge

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
