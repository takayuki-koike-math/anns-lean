module

public import ANNS.ChapterI.CellComparison
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # ANNS III.2.178. Trivializing transport on two simply connected charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.ChapterIII.TwoCharts

open ANNS.AlgebraicTopology ANNS.AlgebraicTopology.Cell


variable {X G ι : Type*} [TopologicalSpace X] [Group G] {a b c : I}
    {w v : (I → X) → G} {p : I → X} {U : ι → Set X}


def PrimitiveOn (w : (I → X) → G) (S : Set X) (d : X → G) : Prop :=
  ∀ p : I → X,Continuous p → (∀ t,p t ∈ S) → w p * d (p 1) = d (p 0)

variable {S T : Set X} {o : X}

theorem primitive_on [SimplyConnectedSpace S] (hw : FlatOn univ w) (ho : o ∈ S) :
    ∃ d : X → G, d o = 1 ∧ PrimitiveOn w S d := by
  have h : FlatOn (univ : Set S) (fun q => w (Subtype.val ∘ q)) :=
    hw.pull continuous_subtypeVal.continuousOn (fun _ _ => trivial)
  let a : S := ⟨o,ho⟩
  have he (p : Path a a) : w (Subtype.val ∘ p) = 1 := by
    change h.rep a (loopClass p) = 1
    rw [Subsingleton.elim (loopClass p) 1,map_one]
  obtain ⟨d,hd,hr⟩ := primitive a h he
  let D (x : X) := if hx : x ∈ S then d ⟨x,hx⟩ else 1
  have hu (x : X) (hx : x ∈ S) : D x = d ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨D,(hu _ ho).trans hd,?_⟩
  intro p hp hs
  rw [hu _ (hs 1),hu _ (hs 0)]
  exact hr (fun t => ⟨p t,hs t⟩) (hp.subtype_mk hs)

theorem primitive_agree (h : IsPathConnected (S ∩ T)) (ho : o ∈ S ∩ T)
    {d e : X → G} (hd : d o = 1) (he : e o = 1)
    (hs : PrimitiveOn w S d) (ht : PrimitiveOn w T e) :
    EqOn d e (S ∩ T) := by
  intro x hx
  obtain ⟨p,hp⟩ := h.joinedIn o ho x hx
  have h₁ := hs p p.continuous (fun t => (hp t).1)
  have h₂ := ht p p.continuous (fun t => (hp t).2)
  rw [p.target,p.source,hd] at h₁
  rw [p.target,p.source,he] at h₂
  exact mul_left_cancel (h₁.trans h₂.symm)

theorem primitive_union [SimplyConnectedSpace S] [SimplyConnectedSpace T]
    (hw : FlatOn univ w) (hs : IsOpen S) (ht : IsOpen T)
    (hc : S ∪ T = univ) (h : IsPathConnected (S ∩ T)) :
    ∃ d : X → G, Related w (fun _ => 1) d := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨d,hd,h₁⟩ := primitive_on hw hx.1
  obtain ⟨e,he,h₂⟩ := primitive_on hw hx.2
  have hag := primitive_agree h hx hd he h₁ h₂
  let f (y : X) := if y ∈ S then d y else e y
  have hS : EqOn f d S := fun _ hy => ite_eq_left hy
  have hT : EqOn f e T := by
    intro y hy
    by_cases hy' : y ∈ S
    · exact (hS hy').trans (hag ⟨hy',hy⟩)
    exact ite_eq_right hy'
  have hv : FlatOn univ (fun _ : I → X => (1 : G)) :=
    ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  refine ⟨f,related_of_local (S:=fun i : Bool => if i then S else T) hw hv
    (by intro i; cases i; exact ht; exact hs) ?_ ?_⟩
  · intro y
    have hy : y ∈ S ∪ T := hc.symm ▸ mem_univ y
    exact hy.elim (fun h' => ⟨true,h'⟩) (fun h' => ⟨false,h'⟩)
  intro i p hp h'
  rw [mul_one]
  cases i with
  | true => exact (congrArg (w p * ·) (hS (h' 1))).trans ((h₁ p hp h').trans (hS (h' 0)).symm)
  | false => exact (congrArg (w p * ·) (hT (h' 1))).trans ((h₂ p hp h').trans (hT (h' 0)).symm)

end ANNS.ChapterIII.TwoCharts
