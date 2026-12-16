module

public import Oka.ProductCharts

/-! Analytic image equations and representations in joint coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable {j : Z ≃ₜ X × Y} {s : I → A.Global} {t : J → B.Global}
variable {w : I ⊕ J → C.Global}


theorem joint (d : Data A B C j)
    (a : A.Coordinates s U) (b : B.Coordinates t V)
    (l : ∀ z, L I J (C.tuple w z) = A.tuple s (j z).1)
    (r : ∀ z, R I J (C.tuple w z) = B.tuple t (j z).2) :
    C.Coordinates w (region j U V) where
  inj := by
    intro x hx y hy e
    apply j.injective
    exact Prod.ext (a.inj hx.1 hy.1 (by rw [← l,← l y,e]))
      (b.inj hx.2 hy.2 (by rw [← r,← r y,e]))
  inverse := inverse a b l r
  image D i x hx := by
    obtain ⟨m,f,hf,ef⟩ := a.image U le_rfl _ (i hx).1
    obtain ⟨n,g,hg,eg⟩ := b.image V le_rfl _ (i hx).2
    let H : Fin m ⊕ Fin n → (I ⊕ J → ℂ) → ℂ := Sum.elim
      (fun k z => f k (L I J z)) (fun k z => g k (R I J z))
    apply join_equations H
    · rintro (k|k)
      · exact (hf k).comp_of_eq ((L I J).analyticAt _) (l x)
      · exact (hg k).comp_of_eq ((R I J).analyticAt _) (r x)
    · have el := (L I J).continuous.tendsto (C.tuple w x)
      have er := (R I J).continuous.tendsto (C.tuple w x)
      rw [l] at el
      rw [r] at er
      filter_upwards [el.eventually ef,er.eventually eg,
        inverse a b l r x (i hx) (· ∈ D) (D.isOpen.mem_nhds hx)] with z hl hr h
      constructor
      · rintro ⟨y,hy,rfl⟩ (k|k)
        · exact hl.mp ⟨_,(i hy).1,(l y).symm⟩ k
        · exact hr.mp ⟨_,(i hy).2,(r y).symm⟩ k
      · intro hh
        obtain ⟨u,hu,eu⟩ := hl.mpr (fun k => hh (.inl k))
        obtain ⟨v,hv,ev⟩ := hr.mpr (fun k => hh (.inr k))
        let y := j.symm (u,v)
        have ey : j y = (u,v) := j.apply_symm_apply _
        have hy : y ∈ region j U V := show j y ∈ (U : Set X) ×ˢ (V : Set Y) by
          rw [ey]; exact ⟨hu,hv⟩
        have e : C.tuple w y = z := parts (by rw [l,ey]; exact eu) (by rw [r,ey]; exact ev)
        exact ⟨y,h y hy e,e⟩
  repr x hx D hd v := by
    obtain ⟨g,hg,eg⟩ := d.rep x s t (a.repr _ hx.1) (b.repr _ hx.2) D hd v
    let P := (L I J).prod (R I J)
    have hp (z : Z) : P (C.tuple w z) = (A.tuple s (j z).1,B.tuple t (j z).2) :=
      Prod.ext (l z) (r z)
    refine ⟨g ∘ P,hg.comp_of_eq (P.analyticAt _) (hp x),?_⟩
    filter_upwards [eg] with y hy h
    exact (hy h).trans (congrArg g (hp y).symm)
end Oka.Grauert.Cartesian
