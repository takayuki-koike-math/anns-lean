module

public import ANNS.ChapterIII.MultiplyForms

/-! # ANNS III.2.17. Transport of columns by a coordinate substitution and a matrix of coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

abbrev Column (U : Opens (H n)) (r : ℕ) := Fin r → Local U

abbrev Entries (U : Opens (H n)) (r s : ℕ) := Fin r → Fin s → Scalar U

def HolomorphicEntries (g : Entries U r s) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (g i j).val U

def act (h : Substitution F U V) (g : Entries U r s) :
    Column V s →ₗ[ℂ] Column U r where
  toFun v i := ∑ j, times (g i j) (h.pullForm (v j))
  map_add' a b := by
    funext i
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a b := by
    funext i
    simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem act_apply (h : Substitution F U V) (g : Entries U r s)
    (v : Column V s) (i : Fin r) :
    act h g v i = ∑ j, times (g i j) (h.pullForm (v j)) := rfl

theorem eval_act (h : Substitution F U V) (g : Entries U r s)
    (v : Column V s) (i : Fin r) (hx : x ∈ U) :
    evaluate U x (act h g v i) = ∑ j,
      (g i j).val x • back (hol F x) (evaluate V (F x) (v j)) := by
  simp only [act_apply,map_sum,eval_times,h.pullForm_apply _ hx]

def component (U : Opens (H n)) (r : ℕ) (t : Side) : Module.End ℂ (Column U r) :=
  LinearMap.pi fun i ↦ (onForms U t).comp (LinearMap.proj i)

theorem component_apply (v : Column U r) (t : Side) (i : Fin r) :
    component U r t v i = onForms U t (v i) := rfl

theorem transform (h : Substitution F U V) (g : Entries U r s)
    (v : Column V s) (t : Side) (i : Fin r) :
    component U r t (act h g v) i =
      (∑ j, differentialWedge t (g i j) (h.pullForm (v j))) +
        act h g (component V s t v) i := by
  simp only [component_apply,act_apply,map_sum,leibniz,h.formula_125,
    Finset.sum_add_distrib]

theorem formula_145_frame (h : Substitution F U V) {g : Entries U r s}
    (hg : HolomorphicEntries g) (v : Column V s) :
    component U r .anti (act h g v) = act h g (component V s .anti v) := by
  funext i
  rw [component_apply,act_apply,map_sum,act_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [anti_times _ (hg i j),component_apply,h.formula_125]

end ANNS.ChapterIII.Bidegree.WithFrame
