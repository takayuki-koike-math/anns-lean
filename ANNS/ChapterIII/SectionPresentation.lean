module

public import ANNS.ChapterIII.SectionScalars

/-! # III.2.166. Local quotient models and the closedness of their compatibility conditions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

/-- The linear map of coefficient rows need only be surjective. In particular, one may
    take any presentation as in (217) after applying theorem B. -/
structure Presentation (M : SheafOfModules.{0} X.R) (U : Opens X) where
  source : Source X U
  I : Type
  [finite : Fintype I]
  s : I → Sec M U
  onto : Function.Surjective (source.combine s)

attribute [scoped instance] Presentation.finite

theorem closed_of_open_preimage {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (o : IsOpenMap f) (u : Function.Surjective f) {S : Set B}
    (c : IsClosed (f ⁻¹' S)) : IsClosed S := by
  have e : f '' (f ⁻¹' S)ᶜ = Sᶜ := Set.image_preimage_eq Sᶜ u
  exact isOpen_compl_iff.mp (e ▸ o _ c.isOpen_compl)

namespace Presentation

variable (P : Presentation M U) (Q : Presentation N V)

abbrev E := P.I → P.source.E
abbrev project : P.E →ₗ[ℝ] Sec M U := P.source.linear P.s

theorem surj : Function.Surjective P.project := P.onto

theorem kernel_closed : IsClosed (P.project.ker : Set P.E) := P.source.closed_zero P.s

theorem quotient : ∃ H : Frechet (Sec M U), let _ := H.t
    Continuous P.project ∧ IsOpenMap P.project :=
  Frechet.quotient P.project P.surj P.kernel_closed

def H : Frechet (Sec M U) := P.quotient.choose

theorem cont : let _ := P.H.t; Continuous P.project := P.quotient.choose_spec.1
theorem isOpen : let _ := P.H.t; IsOpenMap P.project := P.quotient.choose_spec.2

theorem isQuotient : let _ := P.H.t; Topology.IsQuotientMap P.project := by
  let _ := P.H.t
  exact P.isOpen.isQuotientMap P.cont P.surj

theorem closed_compatibility (v : M ⟶ N) (k : W ≤ U) (l : W ≤ V) :
    let _ := P.H.t
    let _ := Q.H.t
    IsClosed {z : Sec M U × Sec N V | rst N k (action v U z.1) = rst N l z.2} := by
  let _ := P.H.t
  let _ := Q.H.t
  apply closed_of_open_preimage (P.isOpen.prodMap Q.isOpen) (P.surj.prodMap Q.surj)
  change IsClosed {z : P.E × Q.E |
    rst N k (action v U (P.source.combine P.s z.1)) = rst N l (Q.source.combine Q.s z.2)}
  have h := P.source.closed_overlap Q.source k l (fun i ↦ action v U (P.s i)) Q.s
  refine Eq.mp (congrArg IsClosed (Set.ext fun z ↦ ?_)) h
  exact (congrArg (fun t ↦ rst N k t = rst N l (Q.source.combine Q.s z.2))
    (P.source.combine_map v P.s z.1).symm).to_iff

theorem closed_match (Q : Presentation M V) (k : W ≤ U) (l : W ≤ V) :
    let _ := P.H.t
    let _ := Q.H.t
    IsClosed {z : Sec M U × Sec M V | rst M k z.1 = rst M l z.2} := by
  let _ := P.H.t
  let _ := Q.H.t
  exact closed_of_open_preimage (P.isOpen.prodMap Q.isOpen) (P.surj.prodMap Q.surj)
    (P.source.closed_overlap Q.source k l P.s Q.s)

end Presentation

end ANNS.ChapterIII.SectionTopology

