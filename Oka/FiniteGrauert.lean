module

public import Oka.DerivedPush
public import Oka.DirectCoherence
public import Oka.FirstCoherence

/-! Grauert's direct image theorem in the finite case, in every cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Transfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {R : TopCat.Sheaf RingCat (TopCat.of Y)}
variable {U V W T : Opens Y} {I L K : Type}
variable {M N : SheafOfModules R}

theorem coherent_via_iso (e : M ≅ N) (hn : Coherent R N) : Coherent R M :=
  coherent_of_mono R e.hom (site_isFiniteType_of_iso e.symm hn.1) hn

theorem coherent_zero (hR : Coherent R (SheafOfModules.unit R)) (h : IsZero M) : Coherent R M := by
  have h0 (U : Opens Y) (s : Sec M U) : s = 0 :=
    congrArg (fun a : M ⟶ M => action a U s) (h.eq_of_src (𝟙 M) 0)
  have hm : Mono (0 : M ⟶ SheafOfModules.unit R) :=
    ⟨fun _ _ _ => h.eq_of_tgt _ _⟩
  apply coherent_of_mono R (0 : M ⟶ SheafOfModules.unit R) _ hR
  apply isFiniteType_of_generators
  intro p
  let U : Opens Y := ⊤
  let s : Unit → Sec M U := fun _ => 0
  suffices hspan : ∀ (W : Over U) (t : Sec M W.left) (q : Y), q ∈ W.left →
      ∃ (T : Over U) (g : T ⟶ W), q ∈ T.left ∧
        res M g.left t ∈ Submodule.span (R.obj.obj (op T.left))
          (Set.range (fun l => res M T.hom (s l))) from
    ⟨U,trivial,generatingSections_over_of_locally_span M U s hspan,
      { finite := inferInstanceAs (Finite Unit) }⟩
  intro W t q hq
  exact ⟨W,𝟙 W,hq,by rw [h0 W.left (res M (Over.Hom.left (𝟙 W : W ⟶ W)) t)]; exact Submodule.zero_mem _⟩

end Oka.Transfer

namespace Oka.FiniteMap.FiniteOn

open AnalyticSheaf Transfer Intrinsic
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Opens B}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ B]
variable (h : FiniteOn π Z D)

abbrev derivedImage (q : ℕ) (M : SheafOfModules.{0} (structureOn V Z)) :=
  ((direct h.ringMap).rightDerived q).obj M

theorem higher_directImage_zero (q : ℕ) (M : SheafOfModules.{0} (structureOn V Z)) :
    IsZero (h.derivedImage (q+1) M) := higher_zero h.ringMap h.finiteOver q M

/-- Grauert, finite case. The source can be singular and of mixed dimension.
q = 0 uses analytic finiteness, and q > 0 uses exactness of the direct image. -/
theorem grauert (q : ℕ) {M : SheafOfModules (structureOn V Z)}
    (hM : Coherent (structureOn V Z) M) :
    Coherent (structureSheaf (E := B) D) (h.derivedImage q M) := by
  cases q with
  | zero => exact coherent_via_iso ((derived_zero h.ringMap h.finiteOver).app M) (h.coherent hM)
  | succ n => exact coherent_zero (structureSheaf_coherent D) (h.higher_directImage_zero n M)

end Oka.FiniteMap.FiniteOn
