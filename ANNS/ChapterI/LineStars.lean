module

public import ANNS.ChapterI.LineTrivial
public import ANNS.ChapterI.IntegralTriangulatedCech

/-! # Every topological line bundle is represented on the fixed cover by stars
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open CousinData TopologicalSpace
universe u
variable {X ι : Type u} [TopologicalSpace X]
structure Good (X ι : Type u) [TopologicalSpace X] where
  U : ι → Set X
  op : ∀ i,IsOpen (U i)
  cover : ∀ x,∃ i,x ∈ U i
  single : ∀ i,ContractibleSpace (U i)
  pair : ∀ i j,(U i ∩ U j).Nonempty → ContractibleSpace ↥(U i ∩ U j)
  triple : ∀ i j k, IsPreconnected (U i ∩ U j ∩ U k)

def stars (T : SimplicialStars.Triangulation X ι) : Good X T.Vertex where
  U := T.openStar
  op := T.isOpen_openStar
  cover := T.openStar_cover
  single i := by
    have h := T.intersection_contractible {i} (Finset.singleton_nonempty _)
    rw [show (⋂ s ∈ ({i} : Finset T.Vertex),T.openStar s) = T.openStar i by simp] at h
    exact h (T.openStar_nonempty i)
  pair i j := by
    have h := T.intersection_contractible {i,j} (Finset.insert_nonempty _ _)
    rw [show (⋂ s ∈ ({i,j} : Finset T.Vertex),T.openStar s) = T.openStar i ∩ T.openStar j by simp] at h
    exact h
  triple i j k := by
    rcases (T.openStar i ∩ T.openStar j ∩ T.openStar k).eq_empty_or_nonempty with h|h
    · rw [h];exact isPreconnected_empty
    have e : (⋂ s ∈ ({i,j,k} : Finset T.Vertex),T.openStar s) =
        T.openStar i ∩ T.openStar j ∩ T.openStar k := by simp [inter_assoc]
    have t := T.intersection_contractible {i,j,k} (Finset.insert_nonempty _ _)
    rw [e] at t
    let := t h
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

structure Data (P : Good X ι) where
  z : ι → ι → X → ℂˣ
  cont : ∀ i j,ContinuousOn (z i j) (P.U i ∩ P.U j)
  law : ∀ i j k x,x ∈ P.U i → x ∈ P.U j → x ∈ P.U k → z i j x * z j k x = z i k x

variable {P : Good X ι}

def Data.cocycle (a : Data P) : Cocycle ι X ℂˣ :=
  ⟨P.U,P.op,P.cover,a.z,a.cont,a.law⟩

def Data.ordinary (a : Data P) : DataClasses X ℂˣ :=
  Quotient.mk (gaugeSetoid X ℂˣ) ⟨ι,a.cocycle⟩

variable {κ : Type u} {c : Cocycle κ X ℂˣ} {s : ι → κ → X → ℂˣ}

def onCover (P : Good X ι) (h : ∀ i,Frame c id (P.U i) (s i)) : Data P where
  z i j := ratio c id (s j) (s i)
  cont i j := (ratio_cont continuous_id (h j) (h i)).mono (fun _ hx ↦ ⟨hx.2,hx.1⟩)
  law i j k x _ _ _ := by unfold ratio; rw [mul_comm,div_mul_div_cancel]

theorem onCover_gauge (P : Good X ι) (h : ∀ i,Frame c id (P.U i) (s i)) :
    GaugeRelated (onCover P h).cocycle c := by
  let D : Change (onCover P h).cocycle c (ι × κ) := {
    W := fun (i,k) ↦ P.U i ∩ c.U k
    opened := fun a ↦ (P.op a.1).inter (c.isOpen_U a.2)
    cover := fun x ↦ ⟨((P.cover x).choose,(c.cover x).choose),
      (P.cover x).choose_spec,(c.cover x).choose_spec⟩
    l := Prod.fst
    r := Prod.snd
    left := fun _ ↦ inter_subset_left
    right := fun _ ↦ inter_subset_right
    ψ := fun a ↦ s a.1 a.2
    cont := fun a ↦ (h a.1).cont _
  }
  apply gauge_of_change D
  rw [D.compatible_iff]
  rintro ⟨i,l⟩ ⟨j,k⟩ x ⟨hi,hl⟩ ⟨hj,hk⟩
  change s i l x * ratio c id (s j) (s i) x = c.transition l k x * s j k x
  rw [ratio_eq (h j) (h i) hj hi (i := l) hl,mul_div_cancel]
  exact (h j).compat l k x hj hl hk

theorem onCover_surjective [MetrizableSpace X] (P : Good X ι) :
    Surjective (Data.ordinary (P := P)) := by
  intro Q
  refine Quotient.inductionOn Q ?_
  rintro ⟨κ,c⟩
  have hs (i : ι) := by
    let := P.single i
    exact frame_on c (P.U i)
  choose s h using hs
  exact ⟨onCover P h,Quotient.sound (onCover_gauge P h)⟩

end ANNS.LineClass
