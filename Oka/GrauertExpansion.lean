module

public import Oka.GrauertRelative
public import Oka.GrauertSeries

/-! The analytic input as a series criterion on restrictions. In contrast to a
finite presentation, the atoms and lifts may be infinite and there is no
condition involving the quotient by boundaries. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
variable {A B D : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D}
variable {E : SheafOfModules.{0} R} {e : E ⟶ A}
variable {A' B' D' : SheafOfModules.{0} R} {b' : A' ⟶ B'} {d' : B' ⟶ D'}
variable {r : B ⟶ B'} {t : D ⟶ D'} {P : Columns D U J} {i : V ≤ U}

open Series


/-- After a surjective parametrization, the restriction has a common family
of atoms tending to zero. On a null sequence of inputs its coefficient tails
are small uniformly on smaller test opens. These are estimates on cochains. -/
def SeriesCriterion (good : Opens Y → Prop) (h : r ≫ d' = d ≫ t) (h' : b' ≫ d' = 0)
    (P : Columns D U J) (i : V ≤ U) : Prop :=
  ∃ (S : Source (bdry h' (P.image t) i).toAddMonoidHom (shrink h P i).toAddMonoidHom)
    (z : ℕ → Z d' (P.image t) i), S.target.null z ∧
    ∀ w : ℕ → Sec A' V × S.L, S.domain.null w →
      ∃ rate : ℕ → ℝ, (∀ k, 0 ≤ rate k) ∧ Tendsto rate atTop (𝓝 0) ∧
        ∀ {W : Opens Y} (k : W ≤ V), good W →
          ∃ F : Expansion (Coeff R W) (fun j => zcut k (z j))
              (fun j => zcut k (shrink h P i (S.p (w j).2))) rate,
            F.reaches (shrink h P (k.trans i)).toAddMonoidHom ∧
            F.sums (bdry h' (P.image t) (k.trans i)).toAddMonoidHom
              (fun j => zcut k (bdry h' (P.image t) i (w j).1))

theorem SeriesCriterion.approx {good : Opens Y → Prop} {h : r ≫ d' = d ≫ t}
    {h' : b' ≫ d' = 0} (a : SeriesCriterion good h h' P i)
    (onto : ∀ z : Z d' (P.image t) i, ∃ y x,
      z = bdry h' (P.image t) i y + shrink h P i x) :
    Approx good h h' P i := by
  obtain ⟨S,z,hz,h⟩ := a
  obtain ⟨w,hw,e⟩ := S.lift onto z hz
  obtain ⟨rate,hr,hr',E⟩ := h w hw
  obtain ⟨n,hn⟩ := (hr'.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨Fin n,inferInstance,fun j => z j,?_⟩
  intro W k hk
  obtain ⟨F,he,hs⟩ := E k hk
  exact F.approximate he _ (fun j => (zcut_add k _ _).symm.trans (congrArg (zcut k) (e j)))
    hs n hn (hr n)

end

section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {C D : Tower R} {r : Restriction C D} {U₀ : Opens Y} {basis : Tests U₀}
variable {q n m : ℕ} {P : Columns (C.X (n+1)) U J}


def SeriesEstimates (r : Restriction C D) (basis : Tests U₀) (p : Y) (m : ℕ) : Prop :=
  ∀ {n : ℕ} {U : Opens Y} {J : Type} {P : Columns (C.X (n+1)) U J},
    Tail r basis m n P → p ∈ U →
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ basis.good V ∧
      SeriesCriterion basis.good (r.comm n) (D.sq' n) P i

theorem SeriesEstimates.estimates (a : SeriesEstimates r basis p m) (c : Comparison r basis) :
    Estimates r basis p m := by
  intro n U J P h hp
  obtain ⟨V,i,hv,hg,hs⟩ := a h hp
  exact ⟨V,i,hv,hg,hs.approx (cone_hit (r.comm n) h.compatible
    (c n (i.trans h.le) hg).1 (c (n+1) (i.trans h.le) hg).2 (D.sq' n))⟩

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable {M : SheafOfModules.{0} A.R}


/-- The analytic condition only refers to the restriction between intersections
of shrinking Stein covers, augmented by the finite matrices already constructed. -/
def PairCover.SeriesBound (C : PairCover A f p) (g : Map A B f)
    (M : SheafOfModules.{0} A.R) : Prop :=
  ∃ basis : Tests C.base,
    (∀ V, basis.good V → SteinOpen B V) ∧ SeriesEstimates (C.reduction g M) basis p C.s.card

variable [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem of_series (g : Map A B f) (b : Atlas B) (hM : Coherent A.R M)
    (h : ∀ y : Y, ∃ C : PairCover A f y, C.SeriesBound g M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply of_estimates g b hM _ q
  intro y
  obtain ⟨C,basis,hb,e⟩ := h y
  exact ⟨C,basis,hb,e.estimates (C.compare g hM hb)⟩

end Oka.Grauert
