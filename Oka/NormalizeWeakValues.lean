module

public import Oka.NormalizeWeakPresheaf
public import Oka.NormalizeDescentLaws

/-! Ring equivalence between actual sections and weak sections over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

def regularValue (a : Atlas A) (U : Opens X) :
    Coeff (imageRing A) U →+* weakSections A U where
  toFun s := ⟨fun x => descend a s x,descend a s,fun _ => descend_weak a s,fun _ => rfl⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact (descend_apply a 0 x.property.1).trans (map_zero _)
  map_one' := by
    apply Subtype.ext
    funext x
    exact (descend_apply a 1 x.property.1).trans (map_one _)
  map_add' s t := by
    apply Subtype.ext
    funext x
    change descend a (s+t) x = descend a s x + descend a t x
    rw [descend_apply a _ x.property.1,descend_apply a _ x.property.1,
      descend_apply a _ x.property.1,map_add]
  map_mul' s t := by
    apply Subtype.ext
    funext x
    change descend a (s*t) x = descend a s x * descend a t x
    rw [descend_apply a _ x.property.1,descend_apply a _ x.property.1,
      descend_apply a _ x.property.1,map_mul]

theorem regularValue_bijective (a : Atlas A) (U : Opens X) :
    Function.Bijective (regularValue a U) := by
  constructor
  · intro s t e
    exact descend_ext a (fun x hx hr => congrFun (congrArg Subtype.val e) ⟨x,hx,hr⟩)
  intro r
  obtain ⟨f,hf,j⟩ := r.property
  obtain ⟨s,t⟩ := realize_section hf
  refine ⟨s,Subtype.ext (funext fun x => ?_)⟩
  have e := x.property
  exact (descend_apply a s e.1).trans ((t ⟨_,lift_mem a e.1⟩).trans
    ((lift_val a e.2 (hf _ e.1)).trans (j x).symm))

def sectionsEquiv (a : Atlas A) (U : Opens X) :
    Coeff (imageRing A) U ≃+* weakSections A U :=
  RingEquiv.ofBijective _ (regularValue_bijective a U)
end Oka.Grauert.Normalize
