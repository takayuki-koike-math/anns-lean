module

public import ANNS.ChapterIII.StrictProductData

/-! # ANNS III.2.71–72. Projections, extensionality and density in a product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

def Data.pair (h : IsComplexSpace S) (f : S ⟶ R) (g : S ⟶ T) : S ⟶ P.obj :=
  (P.universal h f g).choose

@[simp] theorem Data.pair_left (h : IsComplexSpace S) (f : S ⟶ R) (g : S ⟶ T) :
    P.pair h f g ≫ P.left = f :=
  (P.universal h f g).choose_spec.1.1

@[simp] theorem Data.pair_right (h : IsComplexSpace S) (f : S ⟶ R) (g : S ⟶ T) :
    P.pair h f g ≫ P.right = g :=
  (P.universal h f g).choose_spec.1.2

theorem Data.ext (h : IsComplexSpace S) {p q : S ⟶ P.obj}
    (hl : p ≫ P.left = q ≫ P.left) (hr : p ≫ P.right = q ≫ P.right) : p = q :=
  (P.universal h (q ≫ P.left) (q ≫ P.right)).unique ⟨hl,hr⟩ ⟨rfl,rfl⟩

def Data.coordinates (z : P.obj.space) : R.space × T.space :=
  (P.left.val.base z,P.right.val.base z)

theorem Data.coords (h : IsComplexSpace S) (f : S ⟶ R) (g : S ⟶ T) (x : S.space) :
    P.coordinates ((P.pair h f g).val.base x) = (f.val.base x,g.val.base x) :=
  Prod.ext (congrArg (fun i : S ⟶ R => i.val.base x) (P.pair_left h f g))
    (congrArg (fun i : S ⟶ T => i.val.base x) (P.pair_right h f g))

theorem Data.openMap : IsOpenMap P.coordinates := by
  have he : Topology.IsOpenEmbedding P.coordinates :=
    ⟨P.embedding.isEmbedding,by rw [Set.range_eq_univ.mpr (show Function.Surjective P.coordinates from P.onto)]; exact isOpen_univ⟩
  exact he.isOpenMap

def Data.homeo : P.obj.space ≃ₜ R.space × T.space :=
  (Equiv.ofBijective P.coordinates ⟨P.embedding.injective,P.onto⟩).toHomeomorphOfContinuousOpen
    P.embedding.continuous P.openMap

theorem Data.dense {E : Set T.space} (h : Dense E) : Dense (P.right.val.base ⁻¹' E) := by
  have hr : IsOpenMap P.right.val.base := isOpenMap_snd.comp P.openMap
  apply dense_iff_inter_open.mpr
  intro U ho hu
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := h.inter_open_nonempty _ (hr U ho) (hu.image P.right.val.base)
  exact ⟨z,hz,he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
