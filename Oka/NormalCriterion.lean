module

public import Oka.NormalRestriction

/-! An analytic input stated with pointwise bounds on a larger open and normal summability on compacta. No Banach space of coefficients has to be supplied. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
section
open AnalyticSheaf Transfer Stein Series Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {B D B' D' L : SheafOfModules.{0} A.R}
variable {d : B ⟶ D} {d' : B' ⟶ D'} {b' : L ⟶ B'}
variable {r : B ⟶ B'} {t : D ⟶ D'} {P : Columns D U J} {i : V ≤ U}
variable {h : r ≫ d' = d ≫ t} {h' : b' ≫ d' = 0}
variable {S : Source (bdry h' (P.image t) i).toAddMonoidHom (shrink h P i).toAddMonoidHom}
variable {z : ℕ → Z d' (P.image t) i} {m : Majorant (Coeff A.R V) S z}


def NormalCriterion (sm : Montel.Smooth A) (good : Opens Y → Prop) (h : r ≫ d' = d ≫ t)
    (h' : b' ≫ d' = 0) (P : Columns D U J) (i : V ≤ U) (p : Y) : Prop :=
  ∃ (S : Source (bdry h' (P.image t) i).toAddMonoidHom (shrink h P i).toAddMonoidHom)
    (z : ℕ → Z d' (P.image t) i) (m : Majorant (Coeff A.R V) S z)
    (T : Opens Y) (l : T ≤ V), p ∈ T ∧ good T ∧
    (∀ a (x : T), ‖A.ev ⟨x.val,l x.property⟩ a‖ ≤ m.size a) ∧
    ∀ {W : Opens Y} (k : W ≤ T), good W → Nonempty (NormalRestriction sm m (k.trans l))

theorem NormalCriterion.nuclear [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {sm : Montel.Smooth A} {good : Opens Y → Prop}
    (e : NormalCriterion sm good h h' P i p) : NuclearCriterion good h h' P i p := by
  obtain ⟨S,z,m,T,l,hp,hg,he,hw⟩ := e
  refine ⟨S,z,m,T,l,hp,hg,?_⟩
  intro W k hv
  obtain ⟨D⟩ := hw k hv
  exact ⟨D.change (fun a => (norm_nonneg _).trans (he a ⟨p,hp⟩))
    (fun a x => he a ⟨x.val,k x.property⟩)⟩

end

open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
variable {M : SheafOfModules.{0} A.R}

def NormalEstimates {C D : Tower B.R} {U₀ : Opens Y} (sm : Montel.Smooth B)
    (r : Restriction C D) (basis : Tests U₀) (p : Y) (m : ℕ) : Prop :=
  ∀ {n : ℕ} {U : Opens Y} {J : Type} {P : Columns (C.X (n+1)) U J},
    Tail r basis m n P → p ∈ U →
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ basis.good V ∧
      NormalCriterion sm basis.good (r.comm n) (D.sq' n) P i p

def PairCover.NormalBound (C : PairCover A f p) (sm : Montel.Smooth B)
    (g : Map A B f) (M : SheafOfModules.{0} A.R) : Prop :=
  ∃ basis : Tests C.base,
    (∀ V, basis.good V → SteinOpen B V) ∧ NormalEstimates sm (C.reduction g M) basis p C.s.card

theorem of_normal [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (g : Map A B f) (b : Atlas B) (sm : Montel.Smooth B) (hM : Coherent A.R M)
    (h : ∀ y : Y, ∃ C : PairCover A f y, C.NormalBound sm g M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply of_nuclear g b hM _ q
  intro y
  obtain ⟨C,basis,hb,e⟩ := h y
  refine ⟨C,basis,hb,?_⟩
  intro n U J P a hp
  obtain ⟨V,i,hv,hg,hc⟩ := e a hp
  exact ⟨V,i,hv,hg,hc.nuclear⟩

end Oka.Grauert
