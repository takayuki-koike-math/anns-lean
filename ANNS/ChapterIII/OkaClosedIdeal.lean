module

public import ANNS.ChapterIII.ClosedStalkCriterion
public import ANNS.ChapterIII.OkaRingedMap
public import Oka.AnalyticSpaceImageUniversal

/-! # Analytic images as ANNS defining ideals of the actual target -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

open Oka.Transfer (pull pre ρ)
open Oka.Grauert.Nullstellensatz (unitEquiv_germ)

variable (f : X ⟶ Y)

/-- The annihilator of the direct image of the structure sheaf. -/
def definingIdeal : DefiningIdeal (object Y) :=
  ⟨StalkAnnihilator.ideal Y.scalars (ProperImage.directStructure f)⟩

theorem coherent_ideal (h : IsProperMap f.base) : (definingIdeal f).IsCoherent :=
  (coherent_iff_oka _).mpr (ProperImage.ideal_coherent f h)

theorem mem_defining (U : Opens Y) (s : Oka.Transfer.Coeff Y.R U) :
    s ∈ (definingIdeal f).onOpen U ↔ ∀ y, ∀ hy : y ∈ U,
      StalkRing.germ Y.R hy s ∈ ProperImage.equations f y := by
  change (∀ y, ∀ hy : y ∈ U,
    ComplexStalk.germ Y.scalars (SheafOfModules.unit Y.R) hy s ∈
      IdealFamily.asPart Y.scalars (ProperImage.equations f) y) ↔ _
  exact forall_congr' fun y ↦ forall_congr' fun hy ↦ by
    rw [← unitEquiv_germ]
    exact IdealFamily.mem_part Y.scalars _

theorem kernel_eq (U : Opens (object Y).space) (s : Sections (object Y).space U) :
    (map f).val.c.app (op U) s = 0 ↔ s ∈ (definingIdeal f).onOpen U := by
  rw [mem_defining]
  change pull f.lift.σ U s = 0 ↔ _
  refine ⟨fun e y hy ↦ ProperImage.annihilates f hy s e,?_⟩
  intro t
  apply TopCat.Presheaf.section_ext X.R (pre f.base U)
  intro x hx
  obtain ⟨V,i,hv,e⟩ := ProperImage.vanishes f (y := f.base x) hx s (t (f.base x) hx)
  have l : pre f.base V ≤ pre f.base U := fun _ h ↦ i h
  change StalkRing.germ X.R hx (pull f.lift.σ U s) = StalkRing.germ X.R hx 0
  rw [← StalkRing.restrict X.R l hv, Transfer.pull_res f.lift.σ i, e,map_zero,map_zero]

theorem presentation (k : ClosedImmersion f) : ClosedEmbedding.Presentation (map f) :=
  ClosedCriterion.presentation (map f) k.closed (fun x ↦ map_onto f x (k.onto x))

def closedIso (k : ClosedImmersion f) : object X ≅ (definingIdeal f).object :=
  (definingIdeal f).identify (presentation f k) (kernel_eq f)

theorem closedIso_comp (k : ClosedImmersion f) :
    (closedIso f k).hom ≫ (definingIdeal f).inclusionMap = map f :=
  (definingIdeal f).identify_comp (presentation f k) (kernel_eq f)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace
