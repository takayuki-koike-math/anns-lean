module

public import ANNS.ChapterII.ContinuousAtlasClassification
public import ANNS.ChapterII.SmoothChernClass

/-! # ANNS II.3.87. Smooth line-bundle transitions and their continuous images

Smoothness is imposed on the actual double overlaps and on changes of
fiber coordinates. The underlying bundle and topology are those of I.7.26.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical ContDiff Manifold

namespace ANNS.ChapterII.ContinuousAtlas.Smooth
open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open SmoothExponentialSequence
attribute [local instance] has_ext

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι κ τ : Type} {U : ι → Opens X}

def SmoothTransitions (c : Cocycle ι X ℂˣ) : Prop :=
  ∀ i j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞
    (fun x : ↥(opens c i ⊓ opens c j) ↦ (c.transition i j x.val).val)

def SmoothChange {c : Cocycle ι X ℂˣ} {e : Cocycle κ X ℂˣ} (D : Change c e τ) : Prop :=
  ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞
    (fun x : ↥(show Opens X from ⟨D.W i,D.opened i⟩) ↦ (D.ψ i x.val).val)

def SmoothRelated (c : Cocycle ι X ℂˣ) (e : Cocycle κ X ℂˣ) : Prop :=
  ∃ D : Change c e X, D.Compatible ∧ SmoothChange E D

variable {E} {c : Cocycle ι X ℂˣ} {e : Cocycle κ X ℂˣ}

def smoothEdges (hc : SmoothTransitions E c) : A (units E X) (opens c) 1 := fun t ↦
  ⟨(edges c t).val,(smoothUnits E X).res
    (homOfLE (show meet (opens c) t ≤ opens c (t 0) ⊓ opens c (t 1) from
      fun _ h ↦ ⟨h 0,h 1⟩))
    (fun x ↦ Additive.ofMul (c.transition (t 0) (t 1) x.val)) (hc (t 0) (t 1))⟩

theorem forget_injective (n : ℕ) : Function.Injective (cm U (forgetUnits E X) n) := by
  intro a b h
  funext t
  exact Subtype.ext (congrArg (fun z : S (ExponentialSequence.units X).obj (meet U t) ↦ z.val)
    (congrFun h t))

theorem forget_edges (hc : SmoothTransitions E c) :
    cm _ (forgetUnits E X) 1 (smoothEdges hc) = edges c := rfl

theorem smoothClosed (hc : SmoothTransitions E c) :
    d (units E X) (opens c) 1 (smoothEdges hc) = 0 := by
  apply forget_injective (E := E) 2
  rw [← d_cm,forget_edges,map_zero]
  exact closed c

def smoothClass (hc : SmoothTransitions E c) : Hs (units E X) 1 :=
  kappa (units E X) 1 (total c) (cl _ (smoothClosed hc))

theorem smoothClass_forget (hc : SmoothTransitions E c) :
    Sheaf.H.map (forgetUnits E X) 1 (smoothClass hc) =
      globalMap (ExponentialSequence.units X) 1 (cech c) := by
  unfold smoothClass cech
  rw [← kappa_natural,cl_cm,global_apply]
  rfl

theorem smooth_of_edges (a : A (units E X) (opens c) 1)
    (h : cm _ (forgetUnits E X) 1 a = edges c) : SmoothTransitions E c := by
  intro i j
  let W := opens c i ⊓ opens c j
  let z := edge (units E X).obj (opens c) a i j (W := W) inf_le_left inf_le_right
  have hz : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (val ∘ z.val) := z.property
  have e : val ∘ z.val = (fun x : W ↦ (c.transition i j x.val).val) := by
    funext x
    exact congrArg (fun b : (ExponentialSequence.continuousValues X Transition.UnitGroup).group W ↦
      val (b.val x)) (congrArg (fun b ↦ edge (ExponentialSequence.units X).obj (opens c) b
        i j (W := W) inf_le_left inf_le_right) h)
  rw [e] at hz
  exact hz

theorem smoothData (hu : iSup U = ⊤) (a : A (units E X) U 1)
    (ha : d (units E X) U 1 a = 0) :
    SmoothTransitions E (data hu (cm U (forgetUnits E X) 1 a) (by rw [d_cm,ha,map_zero])) :=
  smooth_of_edges a (edges_data hu _ _).symm

end ANNS.ChapterII.ContinuousAtlas.Smooth
