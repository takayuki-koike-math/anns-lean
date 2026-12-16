module

public import Oka.FibreClopenExtension

/-! Near an isolated point of a supported fibre one can separate the corresponding open piece from all other sheets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


def exceptional (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) :=
  {x : X | x ∈ closure ((Z ∩ Fiber f (f x)) \ {x})}

theorem isolate [T1Space X] [NormalSpace X] [T1Space Y]
    (a : Atlas A) (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    (h : x ∉ exceptional f Z) :
    ∃ U W : Opens X, ∃ V : Opens Y, x ∈ U ∧ f x ∈ V ∧
      Disjoint (U : Set X) (W : Set X) ∧ SeparatesOn A U ∧
      ∀ y ∈ Z, f y ∈ V → y ∈ U ⊔ W := by
  have hi : IsClosed (closure ((Z ∩ Fiber f (f x)) \ {x})) := isClosed_closure
  obtain ⟨P,Q,opP,opQ,i,j,d⟩ := normal_separation
    (isClosed_singleton (x := x)) hi (Set.disjoint_singleton_left.mpr h)
  obtain ⟨U,k,hx,hU⟩ := a x ⟨P,opP⟩ (i rfl)
  let W : Opens X := ⟨Q,opQ⟩
  have c : ∀ y ∈ moduleSupport (QuotientSheaf A Z), f y = f x → y ∈ U ⊔ W := by
    rw [quotient_support,hz.closure_eq]
    intro y hy e
    by_cases he : y = x
    · exact Or.inl (he ▸ hx)
    · exact Or.inr (j (subset_closure ⟨⟨hy,e⟩,he⟩))
  obtain ⟨V,hv,t⟩ := (support_proper (f := f) A hz hf).neighbourhood _ c
  refine ⟨U,W,V,hx,hv,d.mono_left k,on_part a hU le_rfl,fun y hy he => t y he ?_⟩
  rwa [quotient_support,hz.closure_eq]

theorem one_side (A : Functions X) (h : Disjoint (U : Set X) (W : Set X))
    (t : Coeff A.R U) : ∃ s : Coeff A.R (U ⊔ W),
      (∀ z : U, A.ev (U := U ⊔ W) ⟨z.val,Or.inl z.property⟩ s = A.ev z t) ∧
      (∀ z : W, A.ev (U := U ⊔ W) ⟨z.val,Or.inr z.property⟩ s = 0) := by
  obtain ⟨s,hs,he⟩ := glue_two (U := U) (W := W) (under A.unit) t (0 : Coeff A.R W)
    (empty_eq A.unit (D := U ⊓ W) (fun _ k => disjoint_left.mp h k.1 k.2) _ _)
  refine ⟨s,fun z => ?_,fun z => ?_⟩
  · exact (A.res le_sup_left z s).symm.trans (congrArg (A.ev z) hs)
  · exact (A.res le_sup_right z s).symm.trans
      ((congrArg (A.ev z) (show ρ A.R le_sup_right s = (0 : Coeff A.R W) from he)).trans
        (map_zero _))
end Oka.Grauert.FibrePairs
