module

public import ANNSUedaBridge.FiniteModelTower

/-! # ANNS IV.8.8. Truncation of comparison coordinates and their germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open JetTopology.FormalPrinciple.Change
open Tower JetStage
namespace ComparisonJet


variable {A B : ANM} {m n l : ℕ}

abbrev Coord (A : ANM) (n : ℕ) := Ringed.Sections (A.jet n).obj.space ⊤

abbrev coeff (A : ANM) (n : ℕ) : ℂ →+* Coord A n := (A.jet n).obj.scalar

abbrev pull {R S : LocRingSpC} (f : R ⟶ S) :
    Ringed.Sections S.space ⊤ →+* Ringed.Sections R.space ⊤ :=
  (f.val.c.app (op ⊤)).hom

theorem pull_comp {R S T : LocRingSpC} (f : R ⟶ S) (g : S ⟶ T)
    (s : Ringed.Sections T.space ⊤) :
    pull f (pull g s) = pull (f ≫ g) s := rfl

theorem pull_coeff {R S : LocRingSpC} (f : R ⟶ S) :
    (pull f).comp S.scalar = R.scalar := RingHom.ext f.property

abbrev cut (A : ANM) (h : m ≤ n) : Coord A n →+* Coord A m :=
  pull (JetStage.inclusion A.I h)

abbrev along (f : A ⟶ B) (n : ℕ) : Coord B n →+* Coord A n :=
  pull (ANM.finiteMap f n)

theorem cut_self (x : Coord A n) : cut A (le_refl n) x = x := by
  unfold cut
  rw [inclusion_id]
  rfl

theorem cut_cut (i : l ≤ m) (j : m ≤ n) (x : Coord A n) :
    cut A i (cut A j x) = cut A (i.trans j) x := by
  unfold cut
  rw [pull_comp,inclusion_comp]

theorem cut_along (f : A ⟶ B) (h : m ≤ n) (x : Coord B n) :
    cut A h (along f n x) = along f m (cut B h x) := by
  unfold cut along
  rw [pull_comp,pull_comp,ANM.finiteMap_natural]

theorem cut_initial (h : m ≤ n) (s : Ringed.Sections A.X.space ⊤) :
    cut A h (pull (A.jetIn n) s) = pull (A.jetIn m) s := by
  unfold cut ANM.jetIn
  rw [pull_comp,inclusion_over]

/-- Use the actual quotient of the ambient stalk at each point of the centre. -/
def value (A : ANM) (n : ℕ) (p : A.I.base) :
    Coord A n →+* Jet (A.I.atPoint p.val) n :=
  (analyticStalk A.I n p).symm.toRingHom.comp
    (germAt (A.jet n).obj (x:=centerPoint A.I n p) (U:=⊤) trivial)

theorem value_germ (p : A.I.base) (s : Coord A n) :
    analyticStalk A.I n p (value A n p s) =
      germAt (A.jet n).obj (x:=centerPoint A.I n p) (U:=⊤) trivial s :=
  (analyticStalk A.I n p).apply_symm_apply _

theorem value_cut (p : A.I.base) (h : m ≤ n) (s : Coord A n) :
    value A m p (cut A h s) = Tower.lower (A.I.atPoint p.val) h (value A n p s) := by
  apply (analyticStalk A.I m p).injective
  rw [value_germ,← induced_truncation,value_germ]
  exact (pullAt_germ _ (centerPoint_map A.I h p) (B:=⊤) trivial s).symm

theorem coord_ext {x y : Coord A n} (h : ∀ p, value A n p x = value A n p y) : x = y := by
  apply TopCat.Presheaf.section_ext (A.jet n).obj.space.sheaf ⊤
  intro z hz
  let p : A.I.base := ⟨z.val,(thick_support A.I n).le z.property⟩
  exact (value_germ p x).symm.trans
    ((congrArg (analyticStalk A.I n p) (h p)).trans (value_germ p y))

end ComparisonJet
end
end ANNS.ChapterIV
