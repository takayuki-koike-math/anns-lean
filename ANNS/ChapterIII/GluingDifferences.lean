module

public import ANNS.ChapterIII.PotentialGerms

/-! # ANNS III.2.100. Pluriharmonic discrepancies glue uniquely even across the common pole set -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

theorem SameAt.symm (he : SameAt A x u v) : SameAt A x v u := by
  obtain ⟨r,hr⟩ := he
  refine ⟨-r,?_⟩
  filter_upwards [hr] with y hy
  constructor
  · have h := hy.1.smul (-1)
    simpa only [Pi.neg_apply,Complex.ofReal_neg,neg_one_smul,Pi.neg_def] using h
  rw [hy.2,add_assoc,Pi.neg_apply,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]

theorem SameAt.trans (he : SameAt A x u v) (he' : SameAt A x v w) :
    SameAt A x u w := by
  obtain ⟨r,hr⟩ := he
  obtain ⟨s,hs⟩ := he'
  refine ⟨s+r,?_⟩
  filter_upwards [hr,hs] with y hy hy'
  constructor
  · simpa only [Pi.add_apply,Complex.ofReal_add,Pi.add_def] using hy'.1.add hy.1
  rw [hy.2,hy'.2,add_assoc,← WithBot.coe_add,Pi.add_apply]

theorem SameAt.comp {p q : Y → WithBot ℝ} (he : SameAt B (F x) p q)
    (hF : A.Regular B F) : SameAt A x (p ∘ F) (q ∘ F) := by
  obtain ⟨r,hr⟩ := he
  exact ⟨r ∘ F,((hF x).1.eventually hr).mono fun y hy ↦ ⟨hy.1.comp (hF y),hy.2⟩⟩

theorem glue (hd : (U : Set X) ⊆ closure {y | v y ≠ ⊥})
    (he : ∀ x ∈ U,SameAt A x u v) :
    ∃! r : X → ℝ,(∀ x ∉ U,r x = 0) ∧
      A.PluriharmonicOn (fun y ↦ (r y : ℂ)) U ∧ EqOn u (v + Plane.ofReal r) U := by
  choose! r hr using he
  let t (x) := if _ : x ∈ U then r x x else 0
  have ht (x) (hx : x ∈ U) : Diff A x u v t := by
    have ha (x) (hx : x ∈ U) : r x =ᶠ[𝓝 x] t := by
      filter_upwards [(hr x hx).near,U.isOpen.mem_nhds hx] with y hy hy'
      change y ∈ U at hy'
      exact (hy.unique (hr y hy') (hd hy')).trans (by simp [t,hy'])
    filter_upwards [hr x hx,(hr x hx).near,U.isOpen.mem_nhds hx,ha x hx] with y hy hn hy' hy''
    refine ⟨hy.1.congr ?_,by rw [← hy'']; exact hy.2⟩
    filter_upwards [hn.near,U.isOpen.mem_nhds hy'] with z hz hz'
    change z ∈ U at hz'
    simp only [t,dite_eq_left hz',hz.unique (hr z hz') (hd hz')]
  refine ⟨t,⟨fun x hx ↦ by simp [t,hx],fun x hx ↦ (ht x hx).self_of_nhds.1,
    fun x hx ↦ (ht x hx).self_of_nhds.2⟩,?_⟩
  rintro s ⟨hs,hp,he'⟩
  funext x
  by_cases hx : x ∈ U
  · have h : Diff A x u v s := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using ⟨hp y hy,he' hy⟩
    exact h.unique (ht x hx) (hd hx)
  simp [hs x hx,t,hx]

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
