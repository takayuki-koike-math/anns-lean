module

public import ANNS.ChapterIII.DiskDegreeDrop
public import ANNS.ChapterIII.DiskProjectionTranslation

/-! # ANNS III.2.88. Projection families at any point of a complex analytic set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
open Atlas.Removal
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
namespace Pieces
variable {L M : List (Piece n)} {P : Piece n}
open Oka Oka.Third

theorem prime_zero (ha : AnalyticSetAt Z 0) (hz : 0 ∈ Z) (hp : (ideal Z 0).IsPrime) :
    ∃ P : Piece n, P.Single 0 ∧ ∀ᶠ y in 𝓝 0, y ∈ Z ↔ y ∈ P.Z := by
  obtain ⟨m,_,_,hD,he⟩ := Oka.Third.parametrization ha hz
  have hdim := (dimension_of_germ he).trans (dominant_dimension hD)
  obtain ⟨L,d,q,_,_,_,hs⟩ := theorem_2_43 ha hz hp hdim
  obtain ⟨r,s,hr,_,hs',_,_,P⟩ := hs _ univ_mem 1 zero_lt_one
  have hb := box_mem L hr hs'
  let Q : Piece n :=
    ⟨m,q,Z ∩ box L r s,project L,disc m r,d,P.data,P.positive,P.degree⟩
  refine ⟨Q,⟨⟨hz,hb⟩,P.maps ⟨hz,hb⟩,?_⟩,?_⟩
  · intro y hy
    change y ∈ Points (project L) (Z ∩ box L r s) (project L 0) at hy
    have h0 : project L 0 = 0 := by simp [project]
    rwa [h0,P.central,mem_singleton_iff] at hy
  filter_upwards [(box_open L r s).eventually_mem hb] with y hy
  exact (and_iff_left hy).symm

theorem prime_piece (ha : AnalyticSetAt Z x) (hz : x ∈ Z) (hp : (ideal Z x).IsPrime) :
    ∃ P : Piece n, P.Single x ∧ ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ P.Z := by
  rw [← centered_ideal] at hp
  obtain ⟨P,hs,he⟩ := prime_zero (centered_analytic ha) (by simpa [centered] using hz) hp
  refine ⟨P.translate x,hs.translate x,(eventually_center x).mpr ?_⟩
  filter_upwards [he] with y hy
  change y + x ∈ Z ↔ y + x - x ∈ P.Z
  rwa [add_sub_cancel_right]

theorem exists_family (ha : AnalyticSetAt Z x) :
    ∃ L : List (Piece n), single L x ∧ ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ support L := by
  have hw : WellFounded ((· > ·) : Ideal (HolGerm (H n)) → Ideal (HolGerm (H n)) → Prop) :=
    IsNoetherian.wf (HolGerm.noetherian _)
  generalize hI : ideal Z x = I
  induction I using hw.induction generalizing Z with
  | h I ih =>
    subst I
    by_cases hz : x ∈ Z
    · by_cases hp : (ideal Z x).IsPrime
      · obtain ⟨P,hs,he⟩ := prime_piece ha hz hp
        exact ⟨[P],⟨hs,trivial⟩,by simpa only [support,union_empty] using he⟩
      obtain ⟨A,B,hA,hB,h₁,h₂,he⟩ := split_nonprime ha hz hp
      obtain ⟨L,hL,hl⟩ := ih _ h₁ hA rfl
      obtain ⟨M,hM,hm⟩ := ih _ h₂ hB rfl
      refine ⟨L ++ M,single_append.mpr ⟨hL,hM⟩,?_⟩
      filter_upwards [he,hl,hm] with y hy hl' hm'
      rw [support_append]
      exact hy.trans (or_congr hl' hm')
    refine ⟨[],trivial,?_⟩
    filter_upwards [Oka.Third.analytic_away ha hz] with y hy
    simp [hy,support]

end Pieces

end ANNS.ChapterIII.DiskExtension
