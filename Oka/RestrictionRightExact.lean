module

public import Oka.RestrictionExact

/-! Reduced restriction is additive and right exact, including on arbitrary nonclosed subsets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (E)

theorem map_restrict (a : M ⟶ N) (s : Sec M U) :
    action ((pullback D c E).map a) _ (restrict D c E s) = restrict D c E (action a U s) :=
  congrArg (fun w : M ⟶ push (map D E) (sheaf D c N E) => action w U s) (naturality D c E a)

scoped instance additivePullback : (pullback D c E).Additive where
  map_add := by
    intro L K a b
    apply hom_ext D c
    rw [CategoryTheory.Functor.map_add (direct (map D E)),Preadditive.comp_add,naturality,naturality,
      naturality,Preadditive.add_comp]

theorem pullback_epi (a : M ⟶ N) [Epi a] : Epi ((pullback D c E).map a) := by
  let _ := (adjunction D c E).isLeftAdjoint
  exact (pullback D c E).map_epi a

theorem right_exact {C : ShortComplex (SheafOfModules.{0} S)}
    (h : C.Exact) [Epi C.g] :
    (C.map (pullback D c E)).Exact ∧ Epi ((C.map (pullback D c E)).g) := by
  let _ := (adjunction D c E).isLeftAdjoint
  refine ⟨ShortComplex.exact_of_g_is_cokernel _ ?_,pullback_epi D c E C.g⟩
  exact CokernelCofork.mapIsColimit _ h.gIsCokernel (pullback D c E)
end Oka.Grauert.Restriction
