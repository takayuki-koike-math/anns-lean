module

public import Oka.FibreComponents

/-! The trace algebra equals the full algebra of functions on the finite set of connected components. -/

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
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]
theorem components_t1 (Z : Set X) (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) :
    T1Space (components Z f p) := by
  constructor
  intro i
  apply ConnectedComponents.isQuotientMap_coe.isClosed_preimage.mp
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
  convert (isClosed_connectedComponent (x := x)) using 1
  exact Set.ext fun _ => ConnectedComponents.coe_eq_coe'

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))


def evaluation (a : Atlas A) (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) (p : Y) :
    algebra a f Z p →ₐ[ℂ] (components Z f p → ℂ) :=
  AlgHom.pi (A := fun _ : components Z f p => ℂ) (fun i => character a (rep i))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem onto_components [NormalSpace X] [T1Space Y] (a : Atlas A)
    (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val)) (p : Y)
    [Finite (components Z f p)] : Function.Surjective (evaluation a f Z p) := by
  let _ := Fintype.ofFinite (components Z f p)
  have := components_t1 Z f p
  have d (i : components Z f p) :
      IsClopen ((ConnectedComponents.mk : points Z f p → components Z f p) ⁻¹' {i}) :=
    (show IsClopen ({i} : Set (components Z f p)) from
      ⟨isClosed_singleton,isOpen_discrete _⟩).preimage ConnectedComponents.continuous_coe
  let s (i : components Z f p) : algebra a f Z p := ⟨_,indicator A hz hf (d i)⟩
  have e (i j : components Z f p) : evaluation a f Z p (s i) j = if j = i then 1 else 0 := by
    change (if ConnectedComponents.mk (rep j) ∈ ({i} : Set (components Z f p)) then
      (1 : ℂ) else 0) = _
    simp only [mk_rep,mem_singleton_iff]
  intro v
  refine ⟨∑ i, v i • s i,?_⟩
  ext j
  simp [map_sum,Finset.sum_apply,Pi.smul_apply,e]

include a b g hz hf

theorem injective_components (p : Y) : Function.Injective (evaluation a f Z p) := by
  intro u v e
  apply Subtype.ext
  funext x
  let i := ConnectedComponents.mk x
  have h := (agree_iff (A := A) (rep i) x).mp
    ((connected_iff a b g hz hf _ _).mp (mk_rep i))
  exact (h _ u.property).symm.trans ((congrFun e i).trans (h _ v.property))

def equivalence (p : Y) : algebra a f Z p ≃ₐ[ℂ] (components Z f p → ℂ) :=
  let _ := finite a b g hz hf p
  AlgEquiv.ofBijective _ ⟨injective_components a b g hz hf p,onto_components a hz.closed hf p⟩

theorem component_number (p : Y) :
    Nat.card (components Z f p) = Module.finrank ℂ (algebra a f Z p) := by
  have := finite a b g hz hf p
  let _ := Fintype.ofFinite (components Z f p)
  rw [(equivalence a b g hz hf p).toLinearEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
end Oka.Grauert.FibrePairs
