module

public import ANNS.ChapterI.IntegralSmallSingularColumns
public import ANNS.ChapterI.IntegralSingularFunctionZero
public import ANNS.ChapterI.IntegralCechComplexCoefficients

/-! # The constant Cech edge is the actual zero singular column

The map assigns the literal constant function to every nonempty tuple.
The inverse uses path-connectedness of the actual intersection; empty
intersections require no coefficient and contribute the zero space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial BigOperators Classical

namespace ANNS.Integral.SmallSingular
open ANNS.SmallSingular

universe u v w
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (F : Type w) [AddCommGroup F]

def tupleOfSimplex {p q : ℕ} (t : Fin (q+1) → κ)
    (s : (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) _⦋p⦌) : CechCochains.Tuple U q := by
  let σ := (intersectionIso X U t).inv.app _ s
  let a : SimplexCategory.toTop.obj ⦋p⦌ := Classical.choice inferInstance
  let x : (⋂ i,U (t i)) := σ.down.hom a
  exact ⟨t,⟨x.val,Set.mem_iInter.mp x.property⟩⟩

def tupleZeroSimplex {q : ℕ} (t : CechCochains.Tuple U q) :
    (CechSimplicial.intersection (inSubset X ∘ U) t.val : SSet) _⦋0⦌ := by
  let x : (⋂ i,U (t.val i)) := ⟨t.property.choose,Set.mem_iInter.mpr t.property.choose_spec⟩
  exact (intersectionIso X U t.val).hom.app _ (TopCat.toSSetObj₀Equiv.symm x)

def constantCochain (q : ℕ) : CechCochains.Cochain U F q →ₗ[ℤ]
    CechSimplicial.Cochain (inSubset X ∘ U) F 0 q where
  toFun a t s := a (tupleOfSimplex X U t s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constantCochain_closed (q : ℕ) (a : CechCochains.Cochain U F q) :
    CechSimplicial.differential (inSubset X ∘ U) F 0 q (constantCochain X U F q a)=0 := by
  funext t s
  rw [CechSimplicial.differential_apply,SimplicialCochains.differential_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  exact add_neg_cancel _

theorem constantCochain_injective (q : ℕ) : Function.Injective (constantCochain X U F q) := by
  intro a b h
  funext t
  exact congrArg (fun c : CechSimplicial.Cochain (inSubset X ∘ U) F 0 q ↦
    c t.val (tupleZeroSimplex X U t)) h

theorem intersection_zero_constant {q : ℕ} (t : Fin (q+1) → κ)
    [PathConnectedSpace (⋂ i,U (t i))]
    (c : SimplicialCochains.Cochain (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F 0)
    (hc : SimplicialCochains.differential (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) F 0 c=0)
    (s z : (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) _⦋0⦌) : c s=c z := by
  let e := intersectionIso X U t
  have hclosed : SimplicialCochains.differential (singular (⋂ i,U (t i))) F 0
      (SimplicialCochains.pullback F e.hom 0 c)=0 := by
    rw [← SimplicialCochains.pullback_differential,hc,map_zero]
  have h := AlgebraicTopology.singular_function_closed_constant (⋂ i,U (t i)) F
    (SimplicialCochains.pullback F e.hom 0 c) hclosed (e.inv.app _ s) (e.inv.app _ z)
  change c (e.hom.app _ (e.inv.app _ s))=c (e.hom.app _ (e.inv.app _ z)) at h
  have hs := congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌) s) e.inv_hom_id
  have hz := congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌) z) e.inv_hom_id
  change e.hom.app _ (e.inv.app _ s)=s at hs
  change e.hom.app _ (e.inv.app _ z)=z at hz
  rwa [hs,hz] at h

def columnZeroEquiv (q : ℕ)
    (hU : ∀ t : Fin (q+1) → κ,(⋂ i,U (t i)).Nonempty → PathConnectedSpace (⋂ i,U (t i))) :
    CechCochains.Cochain U F q ≃ₗ[ℤ]
      (CechSimplicial.differential (inSubset X ∘ U) F 0 q).ker :=
  LinearEquiv.ofBijective ((constantCochain X U F q).codRestrict _ (constantCochain_closed X U F q)) (by
    constructor
    · intro a b h
      exact constantCochain_injective X U F q (congrArg Subtype.val h)
    · intro c
      let a : CechCochains.Cochain U F q := fun t ↦ c.val t.val (tupleZeroSimplex X U t)
      refine ⟨a,Subtype.ext ?_⟩
      funext t s
      let τ := tupleOfSimplex X U t s
      let : PathConnectedSpace (⋂ i,U (t i)) := hU t
        ⟨τ.property.choose,Set.mem_iInter.mpr τ.property.choose_spec⟩
      exact intersection_zero_constant X U F t (c.val t) (congrFun c.property t)
        (tupleZeroSimplex X U τ) s)

theorem constantCochain_coboundary (q : ℕ) (a : CechCochains.Cochain U F q) :
    constantCochain X U F (q+1) (CechComplexCoefficients.differential U F q a)=
      CechSimplicial.coboundary (inSubset X ∘ U) F 0 q (constantCochain X U F q a) := by
  funext t s
  change CechComplexCoefficients.differential U F q a (tupleOfSimplex X U t s)=_
  rw [CechComplexCoefficients.differential_apply,CechSimplicial.coboundary_apply]
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rfl

end ANNS.Integral.SmallSingular
