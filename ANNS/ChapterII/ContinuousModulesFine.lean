module

public import ANNS.ChapterII.ScalarPartitionGerms

/-! # ANNS II.3.64. Modules over the sheaf of complex-valued continuous functions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FunctionRegularity
open SheafModules
variable {X : TopCat.{u}} (P : FunctionRegularity X)

def Partitions : Prop :=
  ∀ (ι : Type u) (U : ι → Set X), (∀ i, IsOpen (U i)) → Set.univ ⊆ ⋃ i, U i →
    ∃ f : ι → X → ℝ, (∀ i x, P.good (fun y ↦ (f i y : ℂ)) x) ∧
      LocallyFinite (fun i ↦ tsupport (f i)) ∧ (∀ i, tsupport (f i) ⊆ U i) ∧
      ∀ x, ∑ᶠ i, f i x = 1

theorem fine_of_partitions (hp : P.Partitions) (F : SheafOfModules.{u} P.sheaf) :
    IsFine P.sheaf F := by
  intro ι U _ hu
  have hc : Set.univ ⊆ ⋃ i, (U i : Set X) := by
    intro x _
    exact Set.mem_iUnion.mpr (Opens.mem_iSup.mp (show x ∈ iSup U by rw [hu]; trivial))
  obtain ⟨f,hf,hl,hs,h⟩ := hp ι _ (fun i ↦ (U i).isOpen) hc
  let a : ι → P.ring ⊤ := fun i ↦ P.sectionOf _ (hf i)
  let e : ι → (F ⟶ F) := fun i ↦ scaleEndo P.sheaf F (a i) (P.central _)
  have he (i : ι) (x : X) : P.evaluate x (a i) = (f i x : ℂ) := rfl
  refine ⟨e,fun i ↦ Set.Subset.trans (scale_support P.sheaf F (a i) (P.central _)
    (isClosed_tsupport (f i)) (fun _ hn ↦ P.outside (he i) hn)) (hs i),?_⟩
  intro x z
  obtain ⟨S,hz,h₁⟩ := P.unity_at f a he hl h x
  have eq (i : ι) : (stalkMap P.sheaf x (e i)).hom z = scalarGerm P.sheaf x (a i) • z :=
    scale_stalk _ F _ (P.central _) x z
  simp_rw [eq]
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_, ← Finset.sum_smul,h₁,one_smul]
  intro i hi
  by_contra hn
  exact hi ((congrArg (· • z) (hz i hn)).trans (zero_smul _ _))

def continuousFunctions (X : TopCat.{u}) : FunctionRegularity X where
  good f x := ContinuousAt f x
  zero _ := continuousAt_const
  one _ := continuousAt_const
  add h k := h.add k
  mul h k := h.mul k
  neg h := h.neg

theorem continuous_partitions (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    (continuousFunctions X).Partitions := by
  intro ι U ho hc
  obtain ⟨f,_,hl,hs,h⟩ := ChapterI.mini_exercise_3_14_ii U ho hc
  exact ⟨fun i ↦ f i,fun i _ ↦ (Complex.continuous_ofReal.comp (f i).continuous).continuousAt,
    hl,hs,h⟩

theorem example_3_64_continuous (X : TopCat.{u}) [T2Space X] [ParacompactSpace X]
    (F : SheafOfModules.{u} (continuousFunctions X).sheaf) :
    IsFine _ F ∧ IsSoft _ F ∧ ∀ q : ℕ, 0 < q → IsZero ((sheafCohomology X _ ⊤ q).obj F) := by
  have hf := fine_of_partitions _ (continuous_partitions X) F
  exact ⟨hf,proposition_3_63_iii _ F hf⟩

end FunctionRegularity

end ANNS.ChapterII
