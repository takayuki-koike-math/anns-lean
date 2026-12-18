module

public import Oka.FibreCohomologySource
public import Oka.FibreCohomologyNormalization

/-! Specialization compares complexes of residue spaces with the actual complexes in fibre cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable (S : ShortComplex (SheafOfModules.{0} X.R))
variable (h : ProperSupport f.base S.X₁) (m : Coherent X.R S.X₁)
variable (l : ProperSupport f.base S.X₂) (n : Coherent X.R S.X₂)
variable (p : ProperSupport f.base S.X₃) (c : Coherent X.R S.X₃)

attribute [local instance] Projection.image_additive

theorem specialization_iso (M : SheafOfModules.{0} X.R)
    (t : IsIso (pointMap f M q y)) : IsIso ((specialization f q y).app M) := by
  have w := (specialize_bijective f M q y).mpr t
  have : Mono ((specialization f q y).app M) :=
    (ModuleCat.mono_iff_injective _).mpr w.1
  have : Epi ((specialization f q y).app M) :=
    (ModuleCat.epi_iff_surjective _).mpr w.2
  exact isIso_of_mono_of_epi _

theorem diagram_iso (a : IsIso (pointMap f S.X₁ q y))
    (b : IsIso (pointMap f S.X₂ q y)) (d : IsIso (pointMap f S.X₃ q y)) :
    IsIso (S.mapNatTrans (specialization f q y)) :=
  @ShortComplex.isIso_of_isIso _ _ _ _ _ (S.mapNatTrans (specialization f q y))
    (specialization_iso _ a)
    (specialization_iso _ b) (specialization_iso _ d)

def diagram (a : IsIso (pointMap f S.X₁ q y))
    (b : IsIso (pointMap f S.X₂ q y)) (d : IsIso (pointMap f S.X₃ q y)) :
    S.map (image f q ⋙ residueFunctor y) ≅ S.map (functor f q y) :=
  let _ := diagram_iso S a b d
  asIso (S.mapNatTrans (specialization f q y))

theorem exact_compare (a : IsIso (pointMap f S.X₁ q y))
    (b : IsIso (pointMap f S.X₂ q y)) (d : IsIso (pointMap f S.X₃ q y)) :
    (S.map (image f q ⋙ residueFunctor y)).Exact ↔ (S.map (functor f q y)).Exact :=
  ShortComplex.exact_iff_of_iso (diagram S a b d)

def homology_compare (a : IsIso (pointMap f S.X₁ q y))
    (b : IsIso (pointMap f S.X₂ q y)) (d : IsIso (pointMap f S.X₃ q y)) :
    (S.map (image f q ⋙ residueFunctor y)).homology ≅ (S.map (functor f q y)).homology :=
  ShortComplex.homologyMapIso (diagram S a b d)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
