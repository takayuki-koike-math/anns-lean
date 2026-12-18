module

public import ANNS.ChapterIII.CrossingEquation

/-! # ANNS III.2.69. Positive integral multiplicities and the local equation in holomorphic coordinates. -/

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

namespace Crossings

open Dimension LocalEquation Along
open scoped ENat nonZeroDivisors

open Principal

def monomial (p : D) (s : Finset (Fin n)) (α : Fin n → ℕ) : Sections (model D).space ⊤ :=
  ∏ i ∈ s, coordSection p i ^ α i

theorem monomial_germ (p : D) (s : Finset (Fin n)) (α : Fin n → ℕ) :
    globalGerm (model D) p (monomial p s α) = ∏ i ∈ s, parameter p i ^ α i := by
  rw [monomial,map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow,coord_germ]

variable {i : model D ⟶ R} {p : D} {s : Finset (Fin n)} {F : Along.Family R}

def mult (i : model D ⟶ R) (p : D) (F : Along.Family R) :=
  orders (parameter p) ((pullFamily i F).germ p)

theorem InChart.monomial (ha : InChart (zeros F) i p s) :
    (∀ j ∈ s, 0 < mult i p F j) ∧
    Associated ((pullFamily i F).germ p)
      (globalGerm (model D) p (monomial p s (mult i p F))) := by
  obtain ⟨_,hd,hu⟩ := (corollary_2_5 (example_2_3_domain D)).2 p
  rw [monomial_germ]
  exact factorization (prime p) (distinct p) s ha.radical

theorem mult_unique {α : Fin n → ℕ}
    (h : Associated ((pullFamily i F).germ p) (globalGerm (model D) p (monomial p s α)))
    (j : Fin n) (hj : j ∈ s) : mult i p F j = α j := by
  let := ((corollary_2_5 (example_2_3_domain D)).2 p).2.1
  rw [monomial_germ] at h
  exact orders_unique (prime p) (distinct p) s α h j hj

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
