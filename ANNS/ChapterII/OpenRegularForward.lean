module

public import ANNS.ChapterII.LocalDRGlobal
public import ANNS.ChapterII.OpenDerivedRepresentative

/-! # ANNS II.3.64–67. Restriction of regularity conditions to an open subspace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Filter Topology

namespace ANNS.ChapterII.FunctionRegularity.OpenRestriction

universe u
open SheafModules
open SheafModules.CompactMV.Intrinsic (ambient onRing onOpen inc)

variable {X : TopCat.{u}} (W : Opens X) (P : FunctionRegularity X)
    (Q : FunctionRegularity (TopCat.of W))

/-- Regularity at a point of W can be tested on the restriction to W. -/
def Compatible : Prop :=
  ∀ (f : X → ℂ) (x : W), Q.good (fun y : W ↦ f y.val) x ↔ P.good f x.val

def embed (A : Opens W) (x : A) : (ambient W).obj A :=
  ⟨x.val.val,x.val,x.property,rfl⟩

def project (A : Opens W) (x : (ambient W).obj A) : A := by
  have h : x.val ∈ W := by
    obtain ⟨y,_,e⟩ := x.property
    exact (show y.val = x.val from e) ▸ y.property
  refine ⟨⟨x.val,h⟩,?_⟩
  obtain ⟨y,hy,e⟩ := x.property
  exact (show y = ⟨x.val,h⟩ from Subtype.ext e) ▸ hy

def forward (h : Compatible W P Q) (A : Opens W) :
    P.ring ((ambient W).obj A) →+* Q.ring A where
  toFun s := ⟨s.val ∘ embed W A,by
    intro x
    obtain ⟨V,hx,i,f,hf⟩ :=
      (show P.represents.sheafify.pred s.val from s.property) (embed W A x)
    let B := (Opens.map (inc W)).obj V
    have hb : B ≤ A := by
      intro y hy
      obtain ⟨z,hz,e⟩ := i.le hy
      exact (show z = y from Subtype.ext e) ▸ hz
    exact ⟨B,hx,homOfLE hb,fun y : W ↦ f y.val,fun y ↦
      ⟨(h _ _).mpr (hf ⟨y.val.val,y.property⟩).1,(hf ⟨y.val.val,y.property⟩).2⟩⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def toLocal (h : Compatible W P Q) : onRing P.sheaf W ⟶ Q.sheaf where
  hom := { app := fun A ↦ RingCat.ofHom (forward W P Q h A.unop)
           naturality := fun _ _ _ ↦ rfl }

end ANNS.ChapterII.FunctionRegularity.OpenRestriction
