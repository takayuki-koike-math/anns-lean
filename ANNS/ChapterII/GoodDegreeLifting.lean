module

public import ANNS.ChapterII.TopologicalComparisonSheaf
public import ANNS.ChapterII.CechFirstGlobal
public import ANNS.ChapterII.CechRefinementDescent
public import ANNS.ChapterI.FlatTransport

/-! # ANNS II.3.81. Lifting sections of a discrete torsor over a contractible chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison

open Comparison ANNS.CousinData
open scoped Classical
open Topology Filter unitInterval

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F]

namespace DegreeOne

/-- The open sets need only have nullhomotopic inclusions. Empty charts
are allowed, including over the empty base. -/
def Trivializing (U : ι → Opens X) : Prop :=
  ∀ i, (sets U i).Nonempty →
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥(U i),X)).Nullhomotopic

theorem trivializing_of_good (h : Good U) : Trivializing U := by
  intro i hi
  have e : (⋂ j : Fin 1, sets U ((fun _ ↦ i) j)) = sets U i := by
    ext x
    exact Set.mem_iInter.trans ⟨fun h ↦ h 0,fun h _ ↦ h⟩
  have ht := h 0 (fun _ ↦ i) (by rw [e]; exact hi)
  rw [e] at ht
  exact (id_nullhomotopic (sets U i)).comp_right ⟨Subtype.val,continuous_subtypeVal⟩

theorem exists_section {E : Type u} [TopologicalSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (h : Trivializing U) (i : ι) :
    ∃ s : C(↥(U i),E), ∀ x, p (s x) = x.val := by
  by_cases hi : (sets U i).Nonempty
  · obtain ⟨x,hx⟩ := h i hi
    obtain ⟨y,hy⟩ := hs x
    obtain ⟨H⟩ := hx.symm
    let b := ContinuousMap.const (↥(U i)) y
    have he (z : U i) : H (0,z) = p (b z) := (H.apply_zero z).trans hy.symm
    let s := hp.liftHomotopy H.toContinuousMap b he
    refine ⟨⟨fun z ↦ s (1,z),s.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_⟩
    intro z
    exact (congrFun (hp.liftHomotopy_lifts H.toContinuousMap b he) (1,z)).trans (H.apply_one z)
  · have : IsEmpty (↥(U i)) := ⟨fun x ↦ hi ⟨_,x.property⟩⟩
    exact ⟨⟨isEmptyElim,continuous_of_discreteTopology⟩,fun x ↦ isEmptyElim x⟩

variable (a : A (GX X G) V 1)

def entry (r s : κ) (x : X) : G :=
  if h : x ∈ V r ⊓ V s then
    (edge (GX X G).obj V a r s (W := V r ⊓ V s) inf_le_left inf_le_right).val ⟨x,h⟩
  else 0

theorem entry_eq (t : Fin 2 → κ) (x : meet V t) :
    entry a (t 0) (t 1) x.val = (a t).val x := by
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k; fin_cases k <;> rfl⟩
  exact dite_eq_left (show x.val ∈ V i ⊓ V j from ⟨x.property 0,x.property 1⟩)

theorem entry_local (r s : κ) :
    IsLocallyConstant (fun x : ↥((V r : Set X) ∩ V s) ↦ entry a r s x.val) := by
  let z := edge (GX X G).obj V a r s (W := V r ⊓ V s) inf_le_left inf_le_right
  rw [show (fun x : ↥((V r : Set X) ∩ V s) ↦ entry a r s x.val) = z.val from
    funext fun x ↦ dite_eq_left x.property]
  exact z.property

theorem entry_add (ha : d (GX X G) V 1 a = 0) (r s t : κ) (x : X)
    (hr : x ∈ V r) (hs : x ∈ V s) (ht : x ∈ V t) :
    entry a r s x + entry a s t x = entry a r t x := by
  let W := V r ⊓ V s ⊓ V t
  let z : W := ⟨x,⟨hr,hs⟩,ht⟩
  unfold entry
  rw [dite_eq_left (show x ∈ V r ⊓ V s from ⟨hr,hs⟩),
    dite_eq_left (show x ∈ V s ⊓ V t from ⟨hs,ht⟩),dite_eq_left (show x ∈ V r ⊓ V t from ⟨hr,ht⟩)]
  exact congrArg (eval G z) (edge_add _ a ha r s t
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)

end DegreeOne

end ANNS.ChapterII.OrderedCech.TopologicalComparison
