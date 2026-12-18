module

public import Oka.IdealClassesRelations

/-! The natural projection via the Leray edge map and its precise kernel. -/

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

def project (P : Ideals S) (M : SheafOfModules.{0} R) :
    let _ := over u q M
    (under M).H q →ₗ[Coeff S ⊤] Sec (quotient c P (Parameter.image u M q)) ⊤ :=
  let _ := over u q M
  (action (proj c P (Parameter.image u M q)) ⊤).comp (edge u q M)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem square (b : Atlas B) (k : Global P) (h : Kills d (pulled u P) v)
    (x : (under M).H q) :
    edge u q N (ClosedChange.mapH u q v x) =
      action (compare u q c d b k h) ⊤ (project u q c P M x) := by
  rw [ClosedChange.edge_map,project,LinearMap.comp_apply,action_comp,compare_comm]

include a b H hf hM

theorem project_onto (l : Local P) :
    Function.Surjective (project u q c P M) := by
  let _ := over u q M
  have e := grauert_on_support u a b hf hM q
  exact ((Generation.epi_iff (proj c P (Parameter.image u M q)) D H e
    (l.coherent D c e)).mp (by infer_instance)).comp
      (show Function.Surjective (edge u q M) from (leray u q a b H hf hM).surjective)

include hr in
theorem project_kernel (K : Ideal (Coeff S ⊤)) :
    let _ := over u q M
    LinearMap.ker (project u q c (AnalyticSets.ext K) M) = kernelClasses u q M K := by
  let _ := over u q M
  have e := grauert_on_support u a b hf hM q
  have k := fromGlobal D c b hr K
  dsimp only
  rw [project,LinearMap.ker_comp,(k.presents D c e.1).kernel D c H e]
end Oka.Grauert.IdealFamily

