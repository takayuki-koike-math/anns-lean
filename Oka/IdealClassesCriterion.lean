module

public import Oka.IdealClassesProjection

/-! A Stein criterion for the comparison to be an isomorphism expressed entirely on sheaf cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {l m : List (Coeff S ⊤)} {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (H : IsStein B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

include a b H hf hM hr in
theorem sections_iff (hN : Coherent R N) (h : Presents d (pulled u (AnalyticSets.ext K)) v) :
    let _ := over u q M
    let _ := over u q N
    IsIso (compare u q c d b (P := AnalyticSets.ext K) ⟨K,rfl⟩ (h.kills d)) ↔
      Function.Surjective (ClosedChange.mapH u q v) ∧
      LinearMap.ker (ClosedChange.mapH u q v) = kernelClasses u q M K := by
  let _ := over u q M
  let _ := over u q N
  have := h.1
  have hF := hf.mono (epi_support M v)
  have l := fromGlobal D c b hr K
  have hc := l.coherent D c (grauert_on_support u a b hf hM q)
  have ht := grauert_on_support u a b hF hN q
  dsimp only
  rw [Generation.iso_iff _ D H hc ht,← project_kernel u q c a b H hf hM hr]
  exact ClosedChange.square_iff (ClosedChange.mapH u q v) (edge u q N)
    (project u q c (AnalyticSets.ext K) M)
    (action (compare u q c d b (P := AnalyticSets.ext K) ⟨K,rfl⟩ (h.kills d)) ⊤)
    (Leray.bijective q u a b H hF hN) (project_onto u q c a b H hf hM l)
    (square u q c d b ⟨K,rfl⟩ (h.kills d))
end Oka.Grauert.IdealFamily
