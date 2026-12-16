module

public import Oka.QuotientProduct
public import Oka.FibrePairGenerators

/-! The algebra of functions induced on a supported fibre by sections over neighbourhoods of its base point. -/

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
abbrev points (Z : Set X) (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) := ↥(Z ∩ Fiber f p)



def atPoint (hv : p ∈ V) (x : points Z f p) : pre f V :=
  atFibre hv ⟨x.val,x.property.2⟩

def trace (hv : p ∈ V) (s : Sec (QuotientSheaf A Z) (pre f V)) (x : points Z f p) :=
  value (atPoint hv x) x.property.1 s

theorem trace_res (i : D ≤ V) (h : p ∈ D) (s : Sec (QuotientSheaf A Z) (pre f V)) :
    trace h (rst _ (pre_le f i) s) = trace (i h) s :=
  funext fun x => value_res _ (atPoint h x) x.property.1 s

def Occurs (A : Functions X) (u : points Z f p → ℂ) : Prop :=
  ∃ (V : Opens Y) (hv : p ∈ V) (s : Sec (QuotientSheaf A Z) (pre f V)), trace hv s = u

variable {u v : points Z f p → ℂ}

theorem common (hu : Occurs A u) (hv : Occurs A v) :
    ∃ (V : Opens Y) (h : p ∈ V) (s t : Sec (QuotientSheaf A Z) (pre f V)),
      trace h s = u ∧ trace h t = v := by
  obtain ⟨V,i,s,rfl⟩ := hu
  obtain ⟨D,j,t,rfl⟩ := hv
  exact ⟨V ⊓ D,⟨i,j⟩,_,_,trace_res inf_le_left _ s,trace_res inf_le_right _ t⟩

theorem constant (a : Atlas A) (c : ℂ) : Occurs A (fun _ : points Z f p => c) := by
  refine ⟨⊤,trivial,action (quotientMap A Z) _ (ρ A.R le_top (a.scalars c)),funext fun x => ?_⟩
  unfold trace
  rw [value_map,A.res,a.ev_scalars]

def algebra (a : Atlas A) (f : TopCat.of X ⟶ TopCat.of Y) (Z : Set X) (p : Y) :
    Subalgebra ℂ (points Z f p → ℂ) where
  carrier := {u | Occurs A u}
  algebraMap_mem' := constant a
  add_mem' := by
    intro u v hu hv
    obtain ⟨V,h,s,t,rfl,rfl⟩ := common (u := u) (v := v) (A := A) hu hv
    exact ⟨V,h,s+t,funext fun x => value_add _ _ _ _⟩
  mul_mem' := by
    intro u v hu hv
    obtain ⟨V,h,s,t,rfl,rfl⟩ := common (u := u) (v := v) (A := A) hu hv
    obtain ⟨w,e⟩ := value_product s t
    exact ⟨V,h,w,funext fun x => e _ _⟩

theorem continuous (hu : Occurs A u) : Continuous u := by
  obtain ⟨V,h,s,rfl⟩ := hu
  exact value_continuous Subtype.val continuous_subtypeVal (fun x => (atPoint h x).property)
    (fun x => x.property.1) s

theorem agree_iff (x y : points Z f p) :
    Agree A f Z x.val y.val ↔ ∀ u : points Z f p → ℂ, Occurs A u → u x = u y := by
  constructor
  · rintro h _ ⟨V,i,s,rfl⟩
    exact h _ _ _ _ _ s
  · intro h V i j _ _ t
    have hv : p ∈ V := (show f x.val = p from x.property.2) ▸ (show f x.val ∈ V from i)
    exact h _ ⟨V,hv,t,rfl⟩
end Oka.Grauert.FibrePairs
