module

public import ANNSUedaBridge.NeighborhoodPicardEquality
public import ANNSUedaBridge.FormalIVInverse
public import ANNSUedaBridge.NeighborhoodModelDefinition
public import ANNS.ChapterII.CompactOpenComparison
public import ANNS.ChapterII.FramePullbackFunctor
public import ANNS.ChapterII.CechBaseStalk
public import ANNS.ChapterII.CechBaseLaws
public import ANNS.ChapterIII.InverseImageCriterion

/-! # ANNS IV.6.9. Restriction of the compact-neighborhood comparison to a smaller subset -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.SteinLimit
open FormalPrinciple.Change
open Function Set
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 5300
set_option Elab.async false

open CategoryTheory.Abelian Along
attribute [local instance] Along.left Along.right Along.additive enough
variable {X : TopCat.{0}} {Z D : Set X} {V : Opens X}
    {F G : AbSheaf X} {n : ℕ}

def inner (h : Z ⊆ D) : TopCat.of Z ⟶ TopCat.of D :=
  TopCat.ofHom ⟨Set.inclusion h,continuous_subtypeVal.subtype_mk _⟩

/-- The inverse image along the smaller inclusion via the larger subset. -/
def traceMap (h : Z ⊆ D) (F : AbSheaf X) :
    Trace.inv D F ⟶ (BaseMap.push (inner h)).obj (Trace.inv Z F) :=
  BaseMap.adjoint (Trace.incl D) (G := (BaseMap.push (inner h)).obj (Trace.inv Z F))
    (BaseMap.unit (Trace.incl Z) F)

theorem traceMap_square (h : Z ⊆ D) (a : F ⟶ G) :
    Trace.map D a ≫ traceMap h G =
      traceMap h F ≫ (BaseMap.push (inner h)).map (Trace.map Z a) := by
  symm
  exact BaseMap.adjoint_square (Trace.incl D)
    (G := (BaseMap.push (inner h)).obj (Trace.inv Z F))
    (G' := (BaseMap.push (inner h)).obj (Trace.inv Z G))
    (BaseMap.unit (Trace.incl Z) F) (BaseMap.unit (Trace.incl Z) G) a _
    ((BaseMap.adj (Trace.incl Z)).unit.naturality a)

theorem traceMap_unit (h : Z ⊆ D) (s : S F.obj V) :
    BaseMap.sec (inner h) (traceMap h F) (Trace.tr D V) (Trace.onSec D F V s) =
      Trace.onSec Z F V s := by
  unfold Trace.onSec
  rw [Trace.unit_eq,Trace.unit_eq]
  exact (BaseMap.sec_unit (Trace.incl D)
    (G := (BaseMap.push (inner h)).obj (Trace.inv Z F))
    (BaseMap.unit (Trace.incl Z) F) V s).symm

theorem traceMap_top (h : Z ⊆ D) (k : D ⊆ (V : Set X)) (s : S F.obj V) :
    BaseMap.sec (inner h) (traceMap h F) ⊤ (Trace.restrictTop D F V k s) =
      Trace.restrictTop Z F V (h.trans k) s := by
  unfold Trace.restrictTop
  rw [AddMonoidHom.comp_apply,BaseMap.sec_res,traceMap_unit]
  rfl

/-- Functoriality on cohomology, proved on sections and then by dimension shifting. -/
theorem traceMap_theta (h : Z ⊆ D) (k : D ⊆ (V : Set X)) (x : ambient F V n) :
    BaseMap.pullSheaf (inner h) (traceMap h F) n (theta k F n x) =
      theta (h.trans k) F n x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨a,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [theta_mk,theta_mk]
    exact (BaseMap.pullSheaf_section (inner h) (traceMap h F)
      (Trace.restrictTop D F V k (sectionsEquiv V F a))).trans
      (congrArg (BaseMap.atTop (Trace.inv Z F)).symm (traceMap_top h k _))
  | succ n ih =>
    obtain ⟨a,rfl⟩ := Ext.covariant_sequence_exact₁ (generator V) (seq F) x
      (Ext.eq_zero_of_injective _) (n₀ := n) rfl
    erw [theta_delta k (seq F) a,theta_delta (h.trans k) (seq F) a]
    exact (BaseMap.pullSheaf_delta (inner h)
      ((seq F).map_of_exact (inverse D)) ((seq F).map_of_exact (inverse Z))
      (traceMap h F) (traceMap h _) (traceMap h _)
      (traceMap_square h (row F).f) (traceMap_square h (row F).g) _).trans
      (congrArg (connectingS ((seq F).map_of_exact (inverse Z)) n) (ih a))

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
