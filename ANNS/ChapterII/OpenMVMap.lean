module

public import ANNS.ChapterII.OpenMVNatural
public import ANNS.ChapterII.LocalDRMap

/-! # ANNS II.3.65–67. Naturality on an arbitrary open and for arbitrary coefficient maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram.Morphism

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
set_option maxRecDepth 4096
variable {D B : Diagram E X} (φ : D.Morphism B)
    {F G : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0} {b : G ⟶ B.K.X 0}
    (h : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K b)

def onOpen (U : Opens X) (n : ℕ) := (φ.f n).component U

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem comm_open (U : Opens X) (n : ℕ) (s : (D.P n).obj U) :
    φ.onOpen U (n+1) (D.dOpen U n s) = B.dOpen U n (φ.onOpen U n s) :=
  (φ.comm n U s).symm

def inducedOpen (U : Opens X) (q : ℕ) :
    D.OpenCohomology U q →ₗ[ℂ] B.OpenCohomology U q :=
  NonnegativeCohomology.cohomologyMap _ (D.squareOpen U) _ (B.squareOpen U)
    (φ.onOpen U) (φ.comm_open U) q

theorem local_induced (e : F ⟶ G) (he : a ≫ φ.map.f 0 = e ≫ b)
    (U : Opens X) (q : ℕ) (x : (OpenH U q).obj F) :
    B.localCompare k U q ((OpenH U q).map e x) =
      φ.inducedOpen U q (D.localCompare h U q x) := by
  rw [localCompare_eq,localCompare_eq]
  have hl := ConcreteCategory.congr_hom
    ((OpenDerived.localIso (Coeff X) U q).inv.naturality e) x
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at hl
  refine (congrArg ((B.openModel U).compare (B.squareOpen U) (B.eval_acyclic k U) q) hl).trans ?_
  exact Model.map_natural (D.eval_acyclic h U) (B.eval_acyclic k U)
    φ.map e he (D.squareOpen U) (B.squareOpen U) (φ.onOpen U) (φ.comm_open U)
    (D.openModel U) (B.openModel U) (fun _ _ ↦ rfl) q _

theorem local_same {b : F ⟶ B.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) B.K b)
    (he : a ≫ φ.map.f 0 = b) (U : Opens X) (q : ℕ) (x : (OpenH U q).obj F) :
    B.localCompare k U q x = φ.inducedOpen U q (D.localCompare h U q x) := by
  have e := φ.local_induced h k (𝟙 F) (he.trans (Category.id_comp b).symm) U q x
  rw [CategoryTheory.Functor.map_id] at e
  exact e

end ANNS.ChapterII.LocalDeRham.Diagram.Morphism
