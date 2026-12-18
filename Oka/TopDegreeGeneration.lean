module

public import Oka.TopDegreeClassSpan

/-! A finite family generates cohomology over the base iff its specializations span every top fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 55000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem same_span {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    (a : U →ₗ[ℂ] V) (e : Function.Bijective a) (s : I → U) (t : I → V)
    (r : ∀ i, t i = a (s i)) :
    Submodule.span ℂ (Set.range s) = ⊤ ↔ Submodule.span ℂ (Set.range t) = ⊤ := by
  rw [funext r,map_spans a e]

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)

theorem spans_criterion {U : Type} [AddCommGroup U] [Module ℂ U] (nC : Coherent Y.R N)
    (s : I → Sec N ⊤) (a : Forster.fibre N y →ₗ[ℂ] U) (e : Function.Bijective a)
    (t : I → U) (r : ∀ i, t i = a (Forster.fibreValue (s i) y)) :
    Forster.SpansAt s y ↔ Submodule.span ℂ (Set.range t) = ⊤ :=
  (Forster.spans_iff_fibre nC s y).trans
    (same_span a e (fun i => Forster.fibreValue (s i) y) t r)

include h m

theorem spans_via (s : I → ↥(Cohomology.H X M q))
    (a : Cohomology.residue f M q y →ₗ[ℂ] ↥(Cohomology.group f M q y))
    (e : Function.Bijective a)
    (c : ∀ v, evaluate f M q y v =
      a (Forster.fibreValue (M := (image f q).obj M) (edge f M q v) y)) :
    Forster.SpansAt (sections f s) y ↔
      Submodule.span ℂ (Set.range fun i => evaluate f M q y (s i)) = ⊤ :=
  spans_criterion (y := y) (on_support f h m q)
    (fun i => edge f M q (s i)) a e
    (fun i => evaluate f M q y (s i)) (fun i => c (s i))

theorem spans_point (s : I → ↥(Cohomology.H X M q))
    (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) q) :
    Forster.SpansAt (sections f s) y ↔
      Submodule.span ℂ (Set.range fun i => evaluate f M q y (s i)) = ⊤ :=
  spans_via h m s (Cohomology.beta f M q y) (beta h m b) (evaluate_apply f M q y)

include S

theorem spans_iff (b : Bound f M q) (s : I → ↥(Cohomology.H X M q)) :
    Spans f s ↔
      ∀ y : Y, Submodule.span ℂ (Set.range fun i => evaluate f M q y (s i)) = ⊤ :=
  (spans_sections S h m s).trans ((Forster.spans_iff (sections f s)).trans
    (forall_congr' fun y => spans_point h m s (b y)))

theorem exists_spanning :
    (∃ s : I → ↥(Cohomology.H X M q), Spans f s) ↔
      ∃ s : I → Sec ((image f q).obj M) ⊤, Thickening.Generates _ s := by
  refine ⟨fun ⟨s,t⟩ => ⟨_,(spans_sections S h m s).mp t⟩,?_⟩
  rintro ⟨s,t⟩
  choose v hv using fun i => (bijective_edge S h m q).2 (s i)
  have e : sections f v = s := funext hv
  exact ⟨v,(spans_sections S h m v).mpr (e.symm ▸ t)⟩
end Oka.Grauert.AnalyticSpace.TopDegree
