module

public import ANNS.ChapterIII.MonomialPanelCover

/-! # ANNS III.2.71–72. Coordinate identities read across the two product projections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2030000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

variable (P : Data (affine m) (affine (n+1))) (Q : Data (affine m) (totalModel n))

variable (a : Form R Z x m (n+1))
    {i : Fin (n+1)} (q : ratioDomain m i) (v : a.domain)
    (he : (project P Q).val.base ((ratioMap Q i).val.base q) =
      (coordinates P a).val.base v)

include he in
theorem read_blocks :
    (fullBlock a.domain).fst.val.base v = (ratioBlock m i).fst.val.base q ∧
    (fullBlock a.domain).snd.val.base v =
      (Coordinates.enter (originPoint n) i ≫ (standard n).morphism).val.base
        ((ratioBlock m i).snd.val.base q) := by
  let u := (ratioMap Q i).val.base q
  have e₁ : P.coordinates ((coordinates P a).val.base v) =
      ((fullBlock a.domain).fst.val.base v,(fullBlock a.domain).snd.val.base v) :=
    P.enter_coords (fullBlock a.domain) (𝟙 _) (𝟙 _) v
  have e₂ : P.coordinates ((project P Q).val.base u) =
      (Q.left.val.base u,(standard n).morphism.val.base (Q.right.val.base u)) :=
    P.coords Q.complex Q.left (Q.right ≫ (standard n).morphism) u
  have e₃ : Q.coordinates u =
      ((ratioBlock m i).fst.val.base q,
        (Coordinates.enter (originPoint n) i).val.base ((ratioBlock m i).snd.val.base q)) :=
    Q.enter_coords (ratioBlock m i) (𝟙 _) (Coordinates.enter (originPoint n) i) q
  have ht := e₁.symm.trans ((congrArg P.coordinates he.symm).trans e₂)
  exact ⟨(congrArg Prod.fst ht).trans (congrArg Prod.fst e₃),
    (congrArg Prod.snd ht).trans
      (congrArg (standard n).morphism.val.base (congrArg Prod.snd e₃))⟩

include he in
theorem read_ordered :
    (∀ k : Fin m, v.val (k.castAdd (n+1)) = q.val (k.castAdd (n+1))) ∧
    v.val (Fin.natAdd m i) = q.val (Fin.natAdd m (Fin.last n)) ∧
    ∀ j : Fin n, v.val (Fin.natAdd m (i.succAbove j)) =
      q.val (Fin.natAdd m (Fin.last n)) * q.val (Fin.natAdd m j.castSucc) := by
  obtain ⟨hl,hr⟩ := read_blocks P Q a q v he
  let b := fullBlock a.domain
  let c := ratioBlock m i
  have h₁ : Slice.first m (n+1) v.val = Slice.first m (n+1) q.val :=
    (b.fst_base v).symm.trans ((congrArg Subtype.val hl).trans (c.fst_base q))
  have h₂ := Coordinates.formula (originPoint n) i (c.snd.val.base q)
  have hx : (show (⊤ : Opens (H (n+1))) from
      (Coordinates.enter (originPoint n) i ≫ (standard n).morphism).val.base
        (c.snd.val.base q)).val = Slice.last m (n+1) v.val :=
    (congrArg Subtype.val hr.symm).trans (b.snd_base v)
  have hz : (originPoint n).val = 0 := rfl
  dsimp only [standard] at h₂ hx
  rw [hx,hz,sub_zero,c.snd_base] at h₂
  exact ⟨congrFun h₁,h₂⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
