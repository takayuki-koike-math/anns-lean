module

public import Oka.AnalyticRelators
public import Oka.RankByMinors

/-! The dimension of a residue fibre is the number of generators minus the rank of a holomorphic matrix. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable {M p} {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}


abbrev relations (t : J → Row S I V) : Matrix I J (Coeff B.R V) :=
  Matrix.of fun k l => D.map V (t l k)

abbrev evaluated (t : J → Row S I V) (x : V) : Matrix I J ℂ :=
  (relations D t).map (B.ev x)

omit [Fintype I] [Fintype J] in
theorem evaluate_row (t : J → Row S I V) (hp : p ∈ V) (l : J) :
    StalkRing.eval D p ∘ rows t hp l = (evaluated D t ⟨p,hp⟩).col l :=
  funext fun k => eval_germ D hp (t l k)

include hc

theorem residue_exact (hs : Generates M s) (ht : Relators s i t) (hp : p ∈ V) :
    LinearMap.ker (columns D c M p (germs c s (i hp))) =
      Submodule.span ℂ (Set.range (evaluated D t ⟨p,hp⟩).col) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    obtain ⟨z,hz,he⟩ := lift_relation D c M p b hc _ (germs_generate c hs (i hp)) x hx
    obtain ⟨w,hw⟩ := decompose c ht hp z hz
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨StalkRing.eval D p ∘ w,?_⟩
    funext k
    rw [Finset.sum_apply,← he k,← hw k,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul,← evaluate_row]
    rfl
  · rintro _ ⟨l,rfl⟩
    have e := project_combination D c M p b hc (germs c s (i hp)) (rows t hp l)
    dsimp only at e
    rw [evaluate_row] at e
    exact e.symm.trans ((congrArg (project D c M p) (row_zero c ht hp l)).trans (map_zero _))

theorem formula (hs : Generates M s) (ht : Relators s i t) (hp : p ∈ V) :
    size D c M p + (evaluated D t ⟨p,hp⟩).rank = Fintype.card I := by
  have h := columns_surjective D c M p b hc _ (germs_generate c hs (i hp))
  have e := LinearMap.finrank_range_add_finrank_ker (columns D c M p (germs c s (i hp)))
  rw [residue_exact D c b hc hs ht hp,Matrix.finrank_span_range_col,LinearMap.range_eq_top.mpr h,
    finrank_top,Module.finrank_pi] at e
  exact e

end Oka.Grauert.LocalRank
