module

public import Oka.SaturationKrull

/-! Germwise membership is exactly interpolation by elements of the submodule to all finite orders at a finite set of points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)

variable (s : Sec M ⊤)

def Agrees (s t : Sec M ⊤) (E : Set Y) (n : E → ℕ) : Prop :=
  ∀ y : E, atPoint c M y.val t - atPoint c M y.val s ∈ power D c M y.val (n y)

def Approximable (E : Set Y) : Prop :=
  ∀ n : E → ℕ, ∃ t ∈ P, Agrees D c s t E n

theorem exact_match (h : s ∈ P) (E : Set Y) : Approximable D c P s E :=
  fun _ => ⟨s,h,fun _ => by rw [sub_self]; exact Submodule.zero_mem _⟩

theorem scaled {r : Coeff S ⊤} {n : E → ℕ}
    (h : ∀ y : E, global S y.val r - 1 ∈ maximal D y.val ^ n y) :
    Agrees D c s (r • s) E n := by
  intro y
  let _ := StalkRing.ring D y.val
  let _ := structureAt c M y.val
  rw [scalar]
  simpa only [sub_smul,one_smul] using Submodule.smul_mem_smul (h y)
    (show atPoint c M y.val s ∈ (⊤ : JetInterpolation.Part c M y.val) from Submodule.mem_top)

variable (b : Atlas B) (hM : Coherent S M)
include b hM

theorem necessary (h : Approximable D c P s E) :
    ∀ y : E, atPoint c M y.val s ∈ localSpan c P y.val := by
  intro y
  obtain ⟨n,k⟩ := jet_order D c P b hM s y.val
  obtain ⟨t,ht,he⟩ := h (fun _ => n)
  exact k t (he y) (element c P ht y.val)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))
include H hs

theorem approximation (k : E.Finite) :
    Approximable D c P s E ↔ ∀ y : E, atPoint c M y.val s ∈ localSpan c P y.val := by
  refine ⟨necessary D c P s b hM,fun h n => ?_⟩
  obtain ⟨r,hr,he⟩ := clear D c P s b H hM hs n k h
  exact ⟨_,hr,scaled D c s he⟩

theorem finite_iff :
    (∀ E : Set Y, E.Finite → Approximable D c P s E) ↔ s ∈ saturate P := by
  rw [mem D c P b hM]
  refine ⟨fun h y => ?_,fun h _ k => (approximation D c P s b hM H hs k).mpr (fun y => h y.val)⟩
  exact necessary D c P s b hM (h _ (finite_singleton y)) ⟨y,rfl⟩
end Oka.Grauert.Saturation
