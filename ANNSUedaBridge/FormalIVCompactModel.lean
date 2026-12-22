module

public import ANNSUedaBridge.FormalSpaceDefinition

/-! # ANNS IV.2.14. Compatible germs on arbitrary subspaces -/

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

/-- Finite jets on the subspace K, locally represented in the ambient ring.
Their values are residue classes of germs. -/
abbrev Stage (R : LocRingSpC) (K : Set R.space) (n : ℕ) :=
  JetStage.Sec (ideal R) n (⊤ : Opens K)

/-- Compatible jets on K. Representability is local and can depend on the order. -/
abbrev B (R : LocRingSpC) (K : Set R.space) :=
  Model.Sec (ideal R) (⊤ : Opens K)

def eval (x : R.space) (hx : x ∈ K) : B R K →+* Tower.Limit ((ideal R).atPoint x) where
  toFun s := s.val ⟨⟨x,hx⟩,trivial⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem ext {s t : B R K} (h : ∀ x (hx : x ∈ K), eval x hx s = eval x hx t) :
    s = t := by
  apply Subtype.ext
  funext p
  exact h p.val.val p.val.property

def truncate (R : LocRingSpC) (K : Set R.space) (n : ℕ) : B R K →+* Stage R K n :=
  JetStage.truncate (ideal R) n _

def recut (R : LocRingSpC) (K : Set R.space) {m n : ℕ} (h : m ≤ n) :
    Stage R K n →+* Stage R K m :=
  JetStage.recut (ideal R) h _

theorem eventually_ambient {X : Type*} [TopologicalSpace X] {C : Set X} {p : C}
    {P : C → Prop} (h : ∀ᶠ y in 𝓝 p, P y) :
    ∀ᶠ z in 𝓝 p.val, ∀ h : z ∈ C, P ⟨z,h⟩ := by
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp h
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  filter_upwards [hV.mem_nhds (show p.val ∈ V from hp)] with z hz
  exact fun h => hU (show (⟨z,h⟩ : C) ∈ Subtype.val ⁻¹' V from hz)

theorem local_eval (s : B R K) (hx : x ∈ K) (n : ℕ) :
    ∃ (V : Opens R.space) (f : Ringed.Sections R.space V),
      x ∈ V ∧ ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ K) (b : y ∈ V),
        Tower.level _ n (eval y hy s) = Tower.take _ n (germAt R b f) := by
  obtain ⟨V,f,hv,he⟩ := s.property ⟨⟨x,hx⟩,trivial⟩ n
  refine ⟨V,f,hv,?_⟩
  exact (eventually_ambient he).mono fun y ht hy => ht hy trivial

/-- Restriction to an arbitrary open part of the center lying inside K. -/
def onPart {C : Set R.space} {W : Opens C} (sub : ∀ y : W, y.val.val ∈ K) :
    B R K →+* Model.Sec (ideal R) W where
  toFun s := ⟨fun p => eval p.val.val (sub p) s,by
    intro p n
    obtain ⟨V,f,hv,he⟩ := local_eval s (sub p) n
    refine ⟨V,f,hv,?_⟩
    filter_upwards [continuous_subtypeVal.continuousAt.eventually he] with y h
    exact fun hy => h (sub ⟨y,hy⟩)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def cut (h : K ⊆ L) : B R L →+* B R K :=
  onPart (fun y => h y.val.property)

theorem cut_eval (h : K ⊆ L) (hx : x ∈ K) (s : B R L) :
    eval x hx (cut h s) = eval x (h hx) s := rfl

theorem cut_trans (h : K ⊆ L) (g : L ⊆ M) (s : B R M) :
    cut h (cut g s) = cut (h.trans g) s := rfl

end Compact

end ANNS.ChapterIV.SteinLimit
