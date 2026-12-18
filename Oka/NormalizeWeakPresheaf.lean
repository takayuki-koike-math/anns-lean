module

public import Oka.NormalizeWeakRing

/-! Weak functions on the regular part, bounded locally also at singular points. -/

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


/-- Domain of the values of a weak section, with no choice of value
at singular points. -/
abbrev regularPart (A : Functions X) (U : Opens X) := ↥((U : Set X) ∩ reg A)

def weakSections (A : Functions X) (U : Opens X) : Subring (regularPart A U → ℂ) where
  carrier := {s | ∃ f, (∀ x ∈ U, Weak A x f) ∧ ∀ x : regularPart A U, s x = f x}
  zero_mem' := ⟨0,fun _ _ => hol_zero.weak,fun _ => rfl⟩
  one_mem' := ⟨1,fun _ _ => hol_one.weak,fun _ => rfl⟩
  add_mem' := by
    rintro s t ⟨f,hf,e⟩ ⟨g,hg,k⟩
    exact ⟨f+g,fun x hx => (hf x hx).add (hg x hx),fun x => congrArg₂ (· + ·) (e x) (k x)⟩
  mul_mem' := by
    rintro s t ⟨f,hf,e⟩ ⟨g,hg,k⟩
    exact ⟨f*g,fun x hx => (hf x hx).mul (hg x hx),fun x => congrArg₂ (· * ·) (e x) (k x)⟩
  neg_mem' := by
    rintro s ⟨f,hf,e⟩
    exact ⟨-f,fun x hx => (hf x hx).neg,fun x => congrArg Neg.neg (e x)⟩

def weakRestrict (A : Functions X) (i : D ≤ U) :
    weakSections A U →+* weakSections A D where
  toFun s := ⟨fun x => s.val ⟨x.val,i x.property.1,x.property.2⟩,by
    obtain ⟨f,hf,e⟩ := s.property
    exact ⟨f,fun _ h => hf _ (i h),fun x => e ⟨x.val,i x.property.1,x.property.2⟩⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def weakPresheaf (A : Functions X) : (Opens X)ᵒᵖ ⥤ RingCat where
  obj U := RingCat.of (weakSections A U.unop)
  map i := RingCat.ofHom (weakRestrict A i.unop.le)
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl
end Oka.Grauert.Normalize
