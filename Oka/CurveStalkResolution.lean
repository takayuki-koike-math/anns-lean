module

public import Oka.CurveStalkMatrix
public import Oka.CurveRelators

/-! Exact two-term free resolutions on stalks throughout a single neighbourhood of a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W Z : Opens Y} {p : Y} {I J L : Type}
variable {N M : SheafOfModules.{0} B.R}
variable (c : Coordinate B)
open ComplexStalk PowerBound Presentation
variable [Fintype I] [Fintype J]
variable {s : I → Sec N U} {i : V ≤ U}
variable {t : J → Sec (tuples B.R I) V}


theorem matrix_injective (hp : p ∈ U) (hi : Independent s p) :
    Function.Injective (matrix c s hp) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨V,i,hv,a,rfl⟩ := repr x hp
  rw [matrix_germ c s hp i] at hx
  obtain ⟨W,hw,j,he⟩ := vanishes hx
  rw [← combine_cut s i j] at he
  obtain ⟨Z,k,hz,hk⟩ := hi _ hw _ he
  rw [← at_res c.atlas.scalars (k.trans j) hz]
  have ha : rst (tuples B.R I) (k.trans j) a = 0 := (cut_cut k j a).symm.trans hk
  rw [ha,at_zero]

theorem matrix_onto (hp : p ∈ U) (hg : Spans s p) :
    Function.Surjective (matrix c s hp) := by
  intro x
  obtain ⟨V,i,hv,a,ha⟩ := germ_expansion c hp hg x
  exact ⟨_,(matrix_germ c s hp i hv a).trans ha⟩

theorem Relators.zero (ht : Relators s i t) (j : W ≤ V) (b : Row B.R J W) :
    combine s (j.trans i) (combine t j b) = 0 := by
  let v : J → Row B.R I V := t
  have he : (show Row B.R I W from combine t j b) = mix v j b := by
    change (∑ l, b l • cut j (v l)) = mix v j b
    funext r
    rw [Finset.sum_apply]
    rfl
  refine (congrArg (combine s (j.trans i)) he).trans ?_
  rw [combine_mix s i v j b]
  have hz (l : J) : combine s i (v l) = 0 := ht.1 l
  simp only [hz,rst_zero,smul_zero,Finset.sum_const_zero]

theorem matrix_exact (hv : p ∈ V) (ht : Relators s i t) :
    Function.Exact (matrix c t hv) (matrix c s (i hv)) := by
  intro x
  constructor
  · obtain ⟨W,j,hw,a,rfl⟩ := repr x hv
    intro hx
    rw [matrix_germ c s _ (j.trans i)] at hx
    obtain ⟨Z,hz,k,he⟩ := vanishes hx
    rw [← combine_cut s (j.trans i) k] at he
    obtain ⟨P,m,hm,b,hb⟩ := ht.2 (k.trans j) _ he p hz
    refine ⟨_,(matrix_germ c t hv (m.trans (k.trans j)) hm b).trans ?_⟩
    rw [hb]
    exact (at_res c.atlas.scalars m hm (rst (tuples B.R I) k a)).trans
      (at_res c.atlas.scalars k hz a)
  · rintro ⟨y,rfl⟩
    obtain ⟨W,j,hw,b,rfl⟩ := repr y hv
    rw [matrix_germ c t hv j,matrix_germ c s _ (j.trans i),ht.zero,at_zero]

theorem resolution (h : Coherent B.R N) (p : Y) :
    ∃ (U V W : Opens Y) (i : V ≤ U) (j : W ≤ V), p ∈ W ∧
      ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (s : I → Sec N U)
        (t : J → Sec (tuples B.R I) V), Fintype.card I = size c N p ∧
          ∀ y, ∀ hy : y ∈ W, ShortLinear (matrix c t (j hy)) (matrix c s (i (j hy))) := by
  obtain ⟨U,hp,I,fI,s,hs,hm⟩ := minimal_generators c.atlas h.1 p
  obtain ⟨V,i,hv,J,fJ,t,ht,hmin⟩ := minimal_relators c h s hp
  obtain ⟨W,j,hw,hW⟩ := independent_near (tuples_finite c) hv
    (independent_of_injective c hmin (tuples_injective c p))
  refine ⟨U,V,W,i,j,hw,I,J,fI,fJ,s,t,(size_eq c hp (spans_of_generates hs p) hm).symm,?_⟩
  intro y hy
  exact ⟨matrix_injective c _ (hW y hy),matrix_exact c _ ht,
    matrix_onto c _ (spans_of_generates hs y)⟩

end Oka.Grauert.Curve
