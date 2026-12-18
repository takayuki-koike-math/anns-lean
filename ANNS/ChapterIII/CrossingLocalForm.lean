module

public import ANNS.ChapterIII.CrossingUnit
public import ANNS.ChapterIII.CrossingMonomial

/-! # ANNS III.2.69. Actual local defining sections with a nowhere vanishing factor, in every normal crossing chart. -/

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

variable {i : model D ⟶ R} {p : D} {s : Finset (Fin n)} {F : Along.Family R}

theorem InChart.equation (ha : InChart (zeros F) i p s) :
    ∃ (U : Opens (model D).space), p ∈ U ∧ ∃ (f : Sections (model D).space U)
      (u : (Sections (model D).space U)ˣ),
      (∀ q : U, Associated ((pullFamily i F).germ q.val) (germAt (model D) q.property f)) ∧
      (∀ j ∈ s, 0 < mult i p F j) ∧
      f = u.val * ∏ j ∈ s, (cut le_top (coordSection p j))^(mult i p F j) := by
  obtain ⟨V,hv,a,he⟩ := (pullFamily i F).local_eq p
  obtain ⟨hp,hm⟩ := ha.monomial
  obtain ⟨W,j,k,hw,u,hu⟩ := unit_equation hv (show p ∈ (⊤ : Opens (model D).space) from trivial)
    ((he ⟨p,hv⟩).symm.trans hm)
  refine ⟨W,hw,cut j a,u,fun q ↦ ?_,hp,?_⟩
  · rw [germ_cut]
    exact he ⟨_,j q.property⟩
  rw [hu,Crossings.monomial,map_prod]
  simp only [map_pow]

theorem chart_of_equation {U : Opens (model D).space} (hu : p ∈ U)
    {f : Sections (model D).space U} {u : (Sections (model D).space U)ˣ}
    (hf : ∀ q : U, Associated ((pullFamily i F).germ q.val) (germAt (model D) q.property f))
    {α : Fin n → ℕ} (hp : ∀ j ∈ s, 0 < α j)
    (he : f = u.val * ∏ j ∈ s, (cut le_top (coordSection p j))^(α j)) :
    InChart (zeros F) i p s := by
  filter_upwards [U.isOpen.mem_nhds hu] with q hq
  have h := value_zero_iff hf ⟨q,hq⟩
  rw [pull_zeros] at h
  refine h.trans ?_
  let v := (model D).value (U := U) ⟨q,hq⟩
  have hc (j : Fin n) : v (cut le_top (coordSection p j)) = q.val j - p.val j := by
    change (model D).germValue q (germAt (model D) hq _) = _
    rw [germ_cut]
    exact coord_value_at p q j
  change v f = 0 ↔ _
  rw [he,map_mul,mul_eq_zero,or_iff_right (u.isUnit.map v).ne_zero,map_prod,
    Finset.prod_eq_zero_iff]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ by
    rw [map_pow,hc,pow_eq_zero_iff (hp j hj).ne',sub_eq_zero]

def MonomialAt (R : LocRingSpC) (F : Along.Family R) (x : R.space) : Prop :=
  ∃ (a : Patch R x) (s : Finset (Fin a.dim)), s.Nonempty ∧
    ∃ (U : Opens (model a.V).space), a.center ∈ U ∧ ∃ (f : Sections (model a.V).space U)
      (u : (Sections (model a.V).space U)ˣ),
      (∀ q : U, Associated ((pullFamily a.i F).germ q.val) (germAt (model a.V) q.property f)) ∧
      (∀ j ∈ s, 0 < mult a.i a.center F j) ∧
      f = u.val * ∏ j ∈ s, (cut le_top (coordSection a.center j))^(mult a.i a.center F j)

theorem normal_iff (F : Along.Family R) (x : R.space) :
    NormalAt R (zeros F) x ↔ MonomialAt R F x := by
  constructor
  · rintro ⟨a,s,hs,ha⟩
    exact ⟨a,s,hs,ha.equation⟩
  rintro ⟨a,s,hs,U,hu,f,u,hf,hp,he⟩
  exact ⟨a,s,hs,chart_of_equation hu hf hp he⟩

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
