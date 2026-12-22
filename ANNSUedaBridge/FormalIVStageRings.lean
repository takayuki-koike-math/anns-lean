module

public import ANNSUedaBridge.FormalIVCompactModel
public import ANNSUedaBridge.FormalIVRestriction

/-! # ANNS IV.2.14. Levelwise descriptions of the sections on K -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

namespace Compact
variable {R : LocRingSpC} {K L M : Set R.space} {U V : Opens R.space} {x : R.space}
open Intrinsic

def stageEval (n : ℕ) (x : R.space) (hx : x ∈ K) :
    Stage R K n →+* Tower.Jet ((ideal R).atPoint x) n where
  toFun s := s.val ⟨⟨x,hx⟩,trivial⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem stage_ext {n : ℕ} {s t : Stage R K n}
    (h : ∀ x (hx : x ∈ K), stageEval n x hx s = stageEval n x hx t) : s = t :=
  Subtype.ext (funext fun p => h p.val.val p.val.property)

theorem stage_local {n : ℕ} (s : Stage R K n) (hx : x ∈ K) :
    ∃ (V : Opens R.space) (f : Ringed.Sections R.space V),
      x ∈ V ∧ ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ K) (b : y ∈ V),
        stageEval n y hy s = Tower.take _ n (germAt R b f) := by
  obtain ⟨V,f,hv,he⟩ := s.property ⟨⟨x,hx⟩,trivial⟩
  exact ⟨V,f,hv,(eventually_ambient he).mono fun y ht hy => ht hy trivial⟩

def stageCut (i : K ⊆ L) (n : ℕ) : Stage R L n →+* Stage R K n where
  toFun s := ⟨fun p => stageEval n p.val.val (i p.val.property) s,by
    intro p
    obtain ⟨V,f,hv,he⟩ := stage_local s (i p.val.property)
    refine ⟨V,f,hv,?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually he] with y h
    exact fun _ => h (i y.property)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem cut_truncate (i : K ⊆ L) (n : ℕ) (s : B R L) :
    stageCut i n (truncate R L n s) = truncate R K n (cut i s) := rfl

/-- Hypotheses at finite order only. The arrow from j to i has kernel of order i+1. -/
structure FiniteLaws (R : LocRingSpC) (K : Set R.space) : Prop where
  onto : ∀ n, Surjective (recut R K (Nat.le_succ n))
  kernel : ∀ {i j : ℕ} (e : i ≤ j), RingHom.ker (recut R K e) =
    RingHom.ker (recut R K (Nat.zero_le j)) ^ (i+1)

def layers (a : FiniteLaws R K) : Layers (Stage R K) where
  res := fun {_ _} h => recut R K h
  one _ _ := JetStage.recut_self _
  comp := fun i j s => JetStage.recut_comp i j s
  onto := a.onto
  ker := a.kernel

/-- Explicitly exchange the two sets of coordinates: points of K and orders n.
No shrinking is required since each order may have its own representatives. -/
def compatible (a : FiniteLaws R K) : B R K ≃+* (layers a).B where
  toFun s := ⟨fun n => truncate R K n s,fun {_ _} h => JetStage.recut_truncate h s⟩
  invFun g := ⟨fun p => ⟨fun n => (g.val n).val p,fun _ m h =>
    congrArg (fun v : Stage R K m => v.val p) (g.property h)⟩,
    fun p n => (g.val n).property p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem compatible_eval (a : FiniteLaws R K) (s : B R K) (n : ℕ) :
    (layers a).ev n (compatible a s) = truncate R K n s := rfl

def restrictLayers (a : FiniteLaws R L) (b : FiniteLaws R K) (i : K ⊆ L) :
    (layers a).Hom (layers b) where
  atLevel := stageCut i
  natural _ _ := rfl

theorem restrictLayers_apply (a : FiniteLaws R L) (b : FiniteLaws R K)
    (i : K ⊆ L) (s : B R L) :
    (restrictLayers a b i).map (compatible a s) = compatible b (cut i s) := rfl

end Compact

end ANNS.ChapterIV.SteinLimit
