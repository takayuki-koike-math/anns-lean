module

public import ANNS.ChapterII.ThreeArcsEntries

/-! # ANNS Exercise II.3(iii), Appendix pp.888–889. The Appendix coordinates on C⁰ and Z¹ and the incidence matrix. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open ANNS.AlgebraicTopology Topology TopologicalComparison Comparison
attribute [local instance] has_ext
open DegreeOne unitInterval
variable {G : Type} [AddCommGroup G]

def vertex (u : Fin 3 → G) : A (GX X G) V 0 :=
  fun t ↦ ⟨fun _ ↦ u (t 0),IsLocallyConstant.const _⟩

def chartPoint (i : Fin 3) : meet V (fun _ : Fin 1 ↦ i) :=
  ⟨(pick i i).val,fun _ ↦ (pick i i).property.1⟩

def zeroEquiv (G : Type) [AddCommGroup G] : (Fin 3 → G) ≃+ A (GX X G) V 0 where
  toFun := vertex
  invFun u i := (u (fun _ ↦ i)).val (chartPoint i)
  left_inv _ := rfl
  right_inv u := by
    funext t
    obtain ⟨i,rfl⟩ : ∃ i, t = fun _ ↦ i :=
      ⟨t 0,funext fun a ↦ congrArg t (show a = 0 by omega)⟩
    apply Subtype.ext
    funext x
    let s := u (fun _ ↦ i)
    have h : ContractibleSpace (meet V (fun _ : Fin 1 ↦ i)) := by
      have he : meet V (fun _ : Fin 1 ↦ i) = V i := by
        ext z; exact ⟨fun hz ↦ hz 0,fun hz _ ↦ hz⟩
      rw [he]; exact patch _
    exact IsLocallyConstant.apply_eq_of_preconnectedSpace
      (f := s.val) s.property (chartPoint i) x
  map_add' _ _ := rfl

def oneEquiv (G : Type) [AddCommGroup G] :
    (Fin 3 → G) ≃+ (d (GX X G) V 1).ker where
  toFun u := ⟨triple (u 0) (u 1) (u 2),triple_closed _ _ _⟩
  invFun z := ![sample z.val 0 1,sample z.val 1 2,sample z.val 2 0]
  left_inv u := by
    funext i
    have hs (j k) : sample (triple (u 0) (u 1) (u 2)) j k = weight (u 0) (u 1) (u 2) j k :=
      triple_entry _ _ _ (pick j k).property.1 (pick j k).property.2
    fin_cases i
    · exact hs 0 1
    · exact hs 1 2
    · exact hs 2 0
  right_inv z := Subtype.ext (determined z.val z.property).symm
  map_add' u v := by
    have he (i j : Fin 3) :
        weight ((u+v) 0) ((u+v) 1) ((u+v) 2) i j =
          weight (u 0) (u 1) (u 2) i j + weight (v 0) (v 1) (v 2) i j := by
      fin_cases i <;> fin_cases j <;> simp [weight,add_comm]
    apply Subtype.ext
    funext t
    exact Subtype.ext (funext fun _ ↦ he (t 0) (t 1))

def incidence (u : Fin 3 → G) : Fin 3 → G := ![u 1-u 0,u 2-u 1,u 0-u 2]

theorem matrix (u : Fin 3 → G) :
    d (GX X G) V 0 (zeroEquiv G u) = (oneEquiv G (incidence u)).val := by
  have e (i j) : u j - u i =
      weight (u 1-u 0) (u 2-u 1) (u 0-u 2) i j := by
    fin_cases i <;> fin_cases j <;> simp [weight]
  funext t
  apply Subtype.ext
  funext x
  unfold d
  rw [coboundary_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul,
    ← sub_eq_add_neg]
  exact e (t 0) (t 1)

end ANNS.ChapterII.OrderedCech.ThreeArcs
