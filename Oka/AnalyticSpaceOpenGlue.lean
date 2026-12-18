module

public import Oka.AnalyticSpaceOpenRestriction

/-! Gluing analytic morphisms on an arbitrary open cover. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace OpenPart
variable {W X Y Z : AnalyticSpace}

variable {I : Type} (U : I → Opens X) (f : ∀ i, space (U i) ⟶ Y)
variable (c : ∀ x : X, ∃ i, x ∈ U i)
variable (e : ∀ i j, restrict (inf_le_left : U i ⊓ U j ≤ U i) ≫ f i =
    restrict (inf_le_right : U i ⊓ U j ≤ U j) ≫ f j)

include e in
theorem overlaps (i j : I) {x : X} (h : x ∈ U i) (k : x ∈ U j) :
    PointData.ofOpen (f i) (⟨x,h⟩ : U i) = PointData.ofOpen (f j) (⟨x,k⟩ : U j) := by
  let p : ↥(U i ⊓ U j) := ⟨x,h,k⟩
  exact (restrict_data inf_le_left (f i) p).symm.trans
    ((congrArg (fun a => PointData.ofOpen a p) (e i j)).trans
      (restrict_data inf_le_right (f j) p))

include c e in
theorem glue : ∃! l : X ⟶ Y, ∀ i, inclusion (U i) ≫ l = f i := by
  choose j k using c
  let d (x : X) := PointData.ofOpen (f (j x)) (⟨x,k x⟩ : U (j x))
  have w (i) (p : U i) : PointData.ofOpen (f i) p = d p.val :=
    overlaps U f e i _ p.property (k _)
  have h : PointData.Locally d := fun x => ⟨U (j x),k x,f (j x),w (j x)⟩
  obtain ⟨l,r,_⟩ := PointData.realize h
  have a (i) : inclusion (U i) ≫ l = f i := by
    apply PointData.hom_ext
    intro p
    have t := PointData.pre_data (inclusion (U i)) l (x := p) rfl
    exact t.symm.trans ((congrArg (PointData.pre ((inclusion (U i)).stalkMap p))
      ((r p.val).trans (w i p).symm)).trans (PointData.restrict_ofOpen (f i) p))
  exact ⟨l,a,fun _ t => local_ext fun x => ⟨_,k x,(t (j x)).trans (a (j x)).symm⟩⟩

include c in
theorem glue_of_local {P : ∀ {T : AnalyticSpace}, (T ⟶ X) → (T ⟶ Y) → Prop}
    (h : ∀ i, P (inclusion (U i)) (f i))
    (m : ∀ {T S : AnalyticSpace} (a : S ⟶ T) {p : T ⟶ X} {q : T ⟶ Y},
      P p q → P (a ≫ p) (a ≫ q))
    (u : ∀ {T : AnalyticSpace} {p : T ⟶ X} {g l : T ⟶ Y}, P p g → P p l → g = l) :
    ∃! l : X ⟶ Y, ∀ i, inclusion (U i) ≫ l = f i := by
  apply glue U f c
  intro i j
  have a := m (restrict (inf_le_left : U i ⊓ U j ≤ U i)) (h i)
  have b := m (restrict (inf_le_right : U i ⊓ U j ≤ U j)) (h j)
  rw [restrict_comp] at a b
  exact u a b
end OpenPart
end Oka.Grauert.AnalyticSpace
