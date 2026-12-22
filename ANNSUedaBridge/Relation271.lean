module

public import ANNSUedaBridge.SumAssembly
public import ANNSUedaBridge.LimitDifferential

/-! # ANNS IV.1.28. The continuous relation map on direct sums. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
open scoped Sequence QuotientGroup
namespace Differential
variable {B A : Sequence} (D : Differential B A)

/-- The two relations are placed in the same summand as in (271). -/
def edge (i : ℕ) : (A.paired B).E i →ₗ[ℂ] A.SumSpace where
  toFun x := A.single i x.1 - A.single (i+1) (A.move i (i+1) (Nat.le_succ i) x.1) +
    A.single i (D.d i x.2)
  map_add' x y := by
    change A.single i (x.1+y.1) - A.single (i+1) (A.move i (i+1) (Nat.le_succ i) (x.1+y.1)) +
      A.single i (D.d i (x.2+y.2)) = _
    simp only [map_add]
    abel
  map_smul' z x := by
    change A.single i (z • x.1) - A.single (i+1) (A.move i (i+1) (Nat.le_succ i) (z • x.1)) +
      A.single i (D.d i (z • x.2)) = _
    simp only [map_smul,RingHom.id_apply,smul_add,smul_sub]

theorem continuous_edge (i : ℕ) : Continuous (D.edge i) :=
  ((A.continuous_single i).comp (continuous_fst :
    Continuous (Prod.fst : A.E i × B.E i → _)) |>.sub
      ((A.continuous_single _).comp ((A.move i _ (Nat.le_succ i)).continuous.comp continuous_fst))).add
    ((A.continuous_single i).comp ((D.d i).continuous.comp continuous_snd))

/-- IV.1.28, equation (271). -/
def relation : (A.paired B).SumSpace →L[ℂ] A.SumSpace :=
  ⟨(A.paired B).assemble D.edge,(A.paired B).assemble_real D.edge D.continuous_edge⟩

theorem relation_apply (i : ℕ) (x : A.E i) (b : B.E i) :
    D.relation ((A.paired B).single i (x,b)) =
      A.single i x - A.single (i+1) (A.move i (i+1) (Nat.le_succ i) x) +
        A.single i (D.d i b) :=
  (A.paired B).assemble_single D.edge i (x,b)

end Differential

end
end ANNS.ChapterIV.JetTopology
