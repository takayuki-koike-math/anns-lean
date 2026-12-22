module

public import ANNS.ChapterIII.KazamaOpenStein
public import ANNS.ChapterIII.SteinStrongComplete
public import ANNS.ChapterIII.PshAtlasJoint
public import ANNS.ChapterIII.SerreOpenCharts

/-! # ANNS III.2.191. Strict exhaustion on a Stein open set in ambient charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

open Kazama.OpenModel Kazama.Suspension

theorem atlas_global (s : Sections (A.object.restrict U).space ⊤) :
    ∃ t : Sections (A.openAtlas U).object.space ⊤, ∀ x : U,
      (A.openAtlas U).object.value (U:=⊤) ⟨x,trivial⟩ t =
        (A.object.restrict U).value (U:=⊤) ⟨x,trivial⟩ s := by
  obtain ⟨f,hf⟩ := asGlobal (R:=A.object) (P:=U) s
  let g : U → ℂ := Atlas.extend (A:=A) f ∘ Subtype.val
  have d : ∀ x : U, (A.openAtlas U).Good g x :=
    fun x => (Atlas.good_open (w:=Atlas.extend (A:=A) f) (fun _ => rfl)).mpr
      (Atlas.extend_good f x.property)
  let t := (A.openAtlas U).ofGood ⊤ g (fun x _ => d x)
  refine ⟨t,fun x => ?_⟩
  exact (Atlas.value t ⟨x,trivial⟩).trans ((Atlas.extend_eq (A:=A) f x).trans
    ((Atlas.value (A:=A) f x).symm.trans (hf x)))

variable [T2Space X] [SecondCountableTopology X]

theorem atlas_stein (s : SteinSpace (A.object.restrict U)) :
    SteinSpace (A.openAtlas U).object := by
  constructor
  · intro K hK
    refine (s.1 K hK).of_isClosed_subset
      (hull_isClosed (example_2_31_i (A.openAtlas U).manifold) K) ?_
    intro x hx b r p
    obtain ⟨t,ht⟩ := atlas_global (A:=A) (U:=U) b
    rw [← ht]
    exact hx t r fun y hy => by rw [ht]; exact p y hy
  intro x y h
  obtain ⟨b,hb⟩ := s.2 x y h
  obtain ⟨t,ht⟩ := atlas_global (A:=A) (U:=U) b
  exact ⟨t,fun a => hb ((ht x).symm.trans (a.trans (ht y)))⟩

theorem strict_on_stein (s : SteinSpace A.object) :
    ∃ f : X → ℝ, A.RealCOn ∞ f univ ∧ A.StrictPshOn (Plane.ofReal f) univ := by
  obtain ⟨v,h,_,k⟩ := Exhaustion.complete_of_stein (example_2_31_i A.manifold) s
  exact ⟨v,(Atlas.space_Ck isOpen_univ).mp h,((Atlas.space_Ck_strict isOpen_univ).mp k).2⟩

end ANNS.ChapterIII.Nemirovski

