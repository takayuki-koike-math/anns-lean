module

public import Oka.TopDegreeRestriction
public import Oka.SaturationLeray
public import Oka.ForsterGlobalFinite

/-! Generation of global cohomology over the ring of the base via the Leray edge map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

theorem map_spans {R U V I : Type} [Ring R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (a : U →ₗ[R] V) (e : Function.Bijective a) (s : I → U) :
    Submodule.span R (Set.range (fun i => a (s i))) = ⊤ ↔
      Submodule.span R (Set.range s) = ⊤ := by
  rw [← (Submodule.map_injective_of_injective e.1).eq_iff,Submodule.map_span,
    Submodule.map_top,LinearMap.range_eq_top.mpr e.2,← Set.range_comp]
  rfl

variable {I : Type}
abbrev over (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) :
    Module (Coeff Y.R ⊤) ↥(Cohomology.H X M q) :=
  Saturation.over f.lift q M

def Spans (f : X ⟶ Y) {M : SheafOfModules.{0} X.R} {q : ℕ}
    (s : I → ↥(Cohomology.H X M q)) : Prop :=
  let _ := over f M q
  Submodule.span (Coeff Y.R ⊤) (Set.range s) = ⊤

def sections (f : X ⟶ Y) {M : SheafOfModules.{0} X.R} {q : ℕ}
    (s : I → ↥(Cohomology.H X M q)) : I → Sec ((image f q).obj M) ⊤ :=
  fun i => edge f M q (s i)

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
include S h m

theorem spans_sections [Fintype I] (s : I → ↥(Cohomology.H X M q)) :
    Spans f s ↔ Thickening.Generates ((image f q).obj M) (sections f s) := by
  rw [← Forster.global_iff S (on_support f h m q)]
  let _ := over f M q
  let a : ↥(Cohomology.H X M q) →ₗ[Coeff Y.R ⊤] Sec ((image f q).obj M) ⊤ :=
    Saturation.edge f.lift q M
  have v : Function.Bijective a := bijective_edge S h m q
  exact (map_spans (R := Coeff Y.R ⊤) (U := ↥(Cohomology.H X M q))
    (V := ↥(Sec ((image f q).obj M) ⊤)) a v s).symm
end Oka.Grauert.AnalyticSpace.TopDegree
