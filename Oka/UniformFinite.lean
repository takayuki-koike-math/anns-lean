module

public import Oka.UniformSections
public import Oka.JetInterpolationCoherent

/-! Finite subfamilies for a prescribed germ module, with no bound on the cardinal of the indexing type. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable {T : Type}

theorem finite_span {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
    [IsNoetherian R E] (v : T → E) :
    ∃ F : Finset T, Submodule.span R (range v) =
      Submodule.span R (range fun j : F => v j.val) := by
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (range v)).mp
    (IsNoetherian.noetherian _)
  choose t ht using fun i : s => hs i.property
  let F := Finset.univ.image t
  refine ⟨F,le_antisymm ?_ (Submodule.span_mono ?_)⟩
  · rw [e]
    apply Submodule.span_mono
    intro z hz
    let i : s := ⟨z,hz⟩
    exact ⟨⟨t i,Finset.mem_image_of_mem t (Finset.mem_univ i)⟩,ht i⟩
  rintro _ ⟨i,rfl⟩
  exact mem_range_self _

def familyAt (s : T → Sec M U) (hp : p ∈ U) : JetInterpolation.Part c M p :=
  let _ := structureAt c M p
  Submodule.span (stalk S p) (range (germs c s hp))

theorem family_mem (s : T → Sec M U) (hp : p ∈ U) (t : T) :
    ComplexStalk.germ c M hp (s t) ∈ familyAt c s hp := by
  let _ := structureAt c M p
  exact Submodule.subset_span (mem_range_self (f := germs c s hp) t)

include D in
theorem finite_at (b : Atlas B) (hM : Coherent S M) (s : T → Sec M U) (hp : p ∈ U) :
    ∃ F : Finset T, familyAt c s hp = familyAt c (fun j : F => s j.val) hp := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c M p hM.1
  exact finite_span (R := stalk S p) (germs c s hp)
end Oka.Grauert.Uniformity
