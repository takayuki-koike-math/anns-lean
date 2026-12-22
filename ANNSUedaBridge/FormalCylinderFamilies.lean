module

public import ANNSUedaBridge.FormalCylinderCoordinates

/-! # ANNS IV.2.10. Locally represented families of holomorphic germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

variable {X : Type} [TopologicalSpace X] {B : X → E d} {x : X}

/-- For a fixed parameter space we may use any continuous map B as centers.
The same function represents all the germs near x. -/
def HasRep (B : X → E d) (x : X) (v : X → G d) (f : E d → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 x, ∃ h : AnalyticAt ℂ f (B z), v z = Oka.germAt f (B z) h

def regular (B : X → E d) (x : X) : Subring (X → G d) where
  carrier := {v | ∃ f, HasRep B x v f}
  zero_mem' := ⟨fun _ => 0,Eventually.of_forall fun _ => ⟨analyticAt_const,rfl⟩⟩
  one_mem' := ⟨fun _ => 1,Eventually.of_forall fun _ => ⟨analyticAt_const,rfl⟩⟩
  add_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g,?_⟩
    filter_upwards [hf,hg] with z ha hb
    obtain ⟨u,e⟩ := ha
    obtain ⟨v,j⟩ := hb
    exact ⟨u.add v,congrArg₂ (· + ·) e j⟩
  neg_mem' := by
    rintro a ⟨f,h⟩
    refine ⟨-f,?_⟩
    filter_upwards [h] with z ha
    obtain ⟨u,e⟩ := ha
    exact ⟨u.neg,congrArg Neg.neg e⟩
  mul_mem' := by
    rintro a b ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f*g,?_⟩
    filter_upwards [hf,hg] with z ha hb
    obtain ⟨u,e⟩ := ha
    obtain ⟨v,j⟩ := hb
    exact ⟨u.mul v,congrArg₂ (· * ·) e j⟩

theorem regular_congr {v w : X → G d} (h : v ∈ regular B x) (e : v =ᶠ[𝓝 x] w) :
    w ∈ regular B x := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  filter_upwards [hf,e] with z g t
  exact t ▸ g

def read (B : X → E d) (x z : X) : regular B x →+* G d :=
  (Pi.evalRingHom _ z).comp (regular B x).subtype

theorem read_apply (v : regular B x) (z : X) : read B x z v = v.val z := rfl

theorem read_surjective (hB : Continuous B) (x : X) : Surjective (read B x x) := by
  intro a
  obtain ⟨f,hf,e⟩ := Oka.exists_germAt_representative a (B x)
  let w : X → G d := fun z => if h : AnalyticAt ℂ f (B z) then Oka.germAt f (B z) h else 0
  have r : w ∈ regular B x := by
    refine ⟨f,?_⟩
    filter_upwards [hB.continuousAt.eventually hf.eventually_analyticAt] with z hz
    exact ⟨hz,by simp [w,hz]⟩
  exact ⟨⟨w,r⟩,by change w x = a; simp [w,hf,e]⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
