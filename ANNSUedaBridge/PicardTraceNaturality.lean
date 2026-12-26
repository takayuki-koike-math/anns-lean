module

public import ANNSUedaBridge.PicardTraceUnits
public import ANNSUedaBridge.PicardTraceRestriction

/-! # ANNS IV.6.9. Naturality with respect to homomorphisms of coefficient sheaves -/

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

variable {X : TopCat.{0}} {Z D : Set X} {V : Opens X}
    {F G : AbSheaf X} {n : ℕ}

def changeCoefficients (e : F ≅ G) (n : ℕ) : Hs F n ≃+ Hs G n where
  toFun := Sheaf.H.map e.hom n
  invFun := Sheaf.H.map e.inv n
  map_add' := map_add _
  left_inv x := by rw [BaseMap.map_compose,e.hom_inv_id,Comparison.map_id]
  right_inv x := by rw [BaseMap.map_compose,e.inv_hom_id,Comparison.map_id]

variable {B : AbSheaf (TopCat.of D)} {C : AbSheaf (TopCat.of Z)}

theorem traceMap_compat (h : Z ⊆ D)
    (a : F ⟶ (BaseMap.push (Trace.incl D)).obj B)
    (b : F ⟶ (BaseMap.push (Trace.incl Z)).obj C)
    (c : B ⟶ (BaseMap.push (inner h)).obj C)
    (e : a ≫ (BaseMap.push (Trace.incl D)).map c = b) :
    BaseMap.adjoint (Trace.incl D) a ≫ c =
      traceMap h F ≫ (BaseMap.push (inner h)).map (BaseMap.adjoint (Trace.incl Z) b) := by
  have q : BaseMap.unit (Trace.incl Z) F ≫
      (BaseMap.push (Trace.incl Z)).map (BaseMap.adjoint (Trace.incl Z) b) = b :=
    ((BaseMap.adj (Trace.incl Z)).homEquiv F C).apply_symm_apply b
  rw [← (BaseMap.adj (Trace.incl D)).homEquiv_naturality_right_symm a c]
  rw [e]
  exact (congrArg (BaseMap.adjoint (Trace.incl D)
    (G := (BaseMap.push (inner h)).obj C)) q.symm).trans
    ((BaseMap.adj (Trace.incl D)).homEquiv_naturality_right_symm
      (Y := (BaseMap.push (inner h)).obj (Trace.inv Z F))
      (BaseMap.unit (Trace.incl Z) F)
      ((BaseMap.push (inner h)).map (BaseMap.adjoint (Trace.incl Z) b)))

/-- Pull a class represented on an open set back to the chosen subset. -/
theorem restrict_along (h : Z ⊆ D) (k : D ⊆ (V : Set X))
    (a : F ⟶ (BaseMap.push (Trace.incl D)).obj B)
    (b : F ⟶ (BaseMap.push (Trace.incl Z)).obj C)
    {g : TopCat.of Z ⟶ TopCat.of D} (e : g = inner h)
    (c : B ⟶ (BaseMap.push g).obj C)
    (q : HEq (a ≫ (BaseMap.push (Trace.incl D)).map c) b)
    (x : Along.ambient F V n) :
    BaseMap.pullSheaf g c n
      (Sheaf.H.map (BaseMap.adjoint (Trace.incl D) a) n (Along.theta k F n x)) =
      Sheaf.H.map (BaseMap.adjoint (Trace.incl Z) b) n (Along.theta (h.trans k) F n x) := by
  subst g
  rw [BaseMap.pullSheaf_square (inner h) (traceMap h F) c _ _
    (traceMap_compat h a b c (eq_of_heq q)),traceMap_theta]

open FramePullback Descent

theorem units_comp {A B C : RingedSpace.{0}} (j : A ⟶ B) (i : B ⟶ C)
    (g : A ⟶ C) (e : j ≫ i = g) :
    HEq (onUnits i ≫ (BaseMap.push i.hom.base).map (onUnits j)) (onUnits g) := by
  subst g
  apply heq_of_eq
  ext U z
  apply (unitSection A _).injective
  exact Additive.toMul.injective (Units.ext rfl)

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
