module

public import ANNS.ChapterIII.PicardDolbeault
public import ANNS.ChapterIII.ExcessDolbeault

/-! # ANNS III.2.141. Chern surjectivity on curves by bidegree and the exponential sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

variable [SigmaCompactSpace X] {n : ℕ}

def additive (b : A.Pure n) (q : ℕ) :
    Dol (ProductBundle.bundle A 1) 0 q ≃+ Hs (O A.object) q := by
  let e := additiveComparison b (ProductBundle.bundle A 1).functionEncoding q
  let u := (SheafOfModules.toSheaf _).mapIso (ProductBundle.lineIso A)
  let t := (Sheaf.functorH.{0} _ q).mapIso u
  exact e.trans (AddEquiv.ofBijective t.hom.hom
    ((ConcreteCategory.isIso_iff_bijective t.hom).mp inferInstance))

theorem exceeds (b : A.Pure n) (q : ℕ) (hq : n < q) : Subsingleton (Hs (O A.object) q) := by
  let _ := dol_excess (P:=ProductBundle.bundle A 1) (p:=0) (q:=q) b (.inr hq)
  exact (additive b q).surjective.subsingleton

variable (b : A.Pure 1) (h : IsComplexSpace A.object)

include b in
theorem c1_surjective : Surjective (Picard.c1 h) := by
  let _ := exceeds b 2 (by decide)
  exact fun a => (obstruction_iff h a).mp (Subsingleton.elim _ _)

omit [T2Space X] [SigmaCompactSpace X] in
theorem c1_injective_of_vanishing (hv : Subsingleton (Hs (O A.object) 1)) :
    Injective (Picard.c1 h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro L hL
  obtain ⟨x,rfl⟩ := (c1_iff h L).mp hL
  rw [Subsingleton.elim x 0,map_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve