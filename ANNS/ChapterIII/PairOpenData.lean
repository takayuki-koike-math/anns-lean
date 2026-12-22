module

public import ANNS.ChapterII.RingedCategory
public import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing

/-! # ANNS III.2.71–72. Gluing a pair of locally ringed spaces along two open immersions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
namespace OpenPair

variable {C X Y W : LocallyRingedSpace.{0}}
    (i : C ⟶ X) (j : C ⟶ Y)
    [LocallyRingedSpace.IsOpenImmersion i] [LocallyRingedSpace.IsOpenImmersion j]

def piece (X Y : LocallyRingedSpace.{0}) : Bool → LocallyRingedSpace.{0}
  | false => X
  | true => Y

def edge : ∀ b, C ⟶ piece X Y b
  | false => i
  | true => j

instance edge_open (b) : LocallyRingedSpace.IsOpenImmersion (edge i j b) := by
  cases b <;> simp only [edge] <;> infer_instance

def pair' : CategoryTheory.GlueData' LocallyRingedSpace.{0} where
  J := Bool
  U := piece X Y
  V _ _ _ := C
  f b _ _ := edge i j b
  f_mono := fun b _ _ => LocallyRingedSpace.IsOpenImmersion.mono _
  f_hasPullback := fun _ _ _ _ _ => by infer_instance
  t _ _ _ := 𝟙 C
  t' a b c h k l := by cases a <;> cases b <;> cases c <;> contradiction
  t_fac a b c h k l := by cases a <;> cases b <;> cases c <;> contradiction
  t_inv _ _ _ := Category.id_comp _
  cocycle a b c h k l := by cases a <;> cases b <;> cases c <;> contradiction

def pair : LocallyRingedSpace.GlueData.{0} where
  toGlueData := CategoryTheory.GlueData.ofGlueData' (pair' i j)
  f_open := by
    change ∀ a b : Bool, LocallyRingedSpace.IsOpenImmersion ((pair' i j).f' a b)
    intro a b
    by_cases e : a = b
    · subst b
      infer_instance
    · simp only [CategoryTheory.GlueData'.f',dite_eq_right e]
      have h : LocallyRingedSpace.IsOpenImmersion ((pair' i j).f a b e) := edge_open i j a
      exact LocallyRingedSpace.IsOpenImmersion.comp _ _

abbrev space := (pair i j).toGlueData.glued

abbrev left : X ⟶ space i j := (pair i j).toGlueData.ι false
abbrev right : Y ⟶ space i j := (pair i j).toGlueData.ι true

theorem cover (x : space i j) :
    x ∈ range (left i j).base ∨ x ∈ range (right i j).base := by
  obtain ⟨b,y,hy⟩ := (pair i j).ι_jointly_surjective x
  change Bool at b
  cases b with
  | false => exact Or.inl ⟨y,hy⟩
  | true => exact Or.inr ⟨y,hy⟩

end OpenPair

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
