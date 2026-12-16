module

public import Oka.GrauertExpansion
public import Oka.GrauertChange

/-! From a single majorized expansion on a larger open and change of base
to coherence of the actual higher direct images on a smaller open. -/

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


open Summation


def zcutHom (P : Columns D U J) (i : V ≤ U) (k : W ≤ V) : Z d P i →+ Z d P (k.trans i) where
  toFun := zcut k
  map_zero' := Subtype.ext (Prod.ext (rst_zero _ _) (funext fun _ => map_zero _))
  map_add' := zcut_add _

theorem zcut_twice (k : W ≤ V) (l : T ≤ W) (x : Z d P i) :
    zcut l (zcut k x) = zcut (l.trans k) x :=
  Subtype.ext (Prod.ext (rst_rst _ _ _ _) (cut_cut _ _ _))

def NuclearCriterion (good : Opens Y → Prop) (h : r ≫ d' = d ≫ t) (h' : b' ≫ d' = 0)
    (P : Columns D U J) (i : V ≤ U) (p : Y) : Prop :=
  ∃ (S : Source (bdry h' (P.image t) i).toAddMonoidHom (shrink h P i).toAddMonoidHom)
    (z : ℕ → Z d' (P.image t) i) (m : Majorant (Coeff R V) S z)
    (T : Opens Y) (l : T ≤ V), p ∈ T ∧ good T ∧
    ∀ {W : Opens Y} (k : W ≤ T), good W →
      Nonempty (m.Change (ρ R (k.trans l)) (zcutHom (P.image t) i (k.trans l))
        (zcut (k.trans l)) (rst A' (k.trans l)) (bdry h' (P.image t) ((k.trans l).trans i))
        (shrink h P ((k.trans l).trans i)))

theorem NuclearCriterion.approx {good : Opens Y → Prop} {h : r ≫ d' = d ≫ t}
    {h' : b' ≫ d' = 0} (a : NuclearCriterion good h h' P i p)
    (onto : ∀ z : Z d' (P.image t) i, ∃ y x,
      z = bdry h' (P.image t) i y + shrink h P i x) :
    ∃ (T : Opens Y) (j : T ≤ U), p ∈ T ∧ good T ∧ Approx good h h' P j := by
  obtain ⟨S,z,m,T,l,hp,hg,E⟩ := a
  obtain ⟨w,hw,e⟩ := S.lift onto z m.atom
  obtain ⟨N,c,hc,hu,hk⟩ := m.cutoff w hw
  let x n := shrink h P i (S.p (w n).2)
  refine ⟨T,l.trans i,hp,hg,Fin N,inferInstance,fun n => zcut l (x n),?_⟩
  intro W k hW
  obtain ⟨D⟩ := E k hW
  have eq : (fun n : Fin N => zcut k (zcut l (x n))) = (fun n : Fin N => zcut (k.trans l) (x n)) :=
    funext (fun n => zcut_twice l k (x n))
  rw [eq]
  apply D.approximate w hw _ hc hu hk
  intro n
  have he := congrArg (zcut (k.trans l)) (e n)
  change zcut _ (bdry h' _ i (w n).1 + x n) = _ at he
  rw [zcut_add,zcut_bdry] at he
  exact he

end

section
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {C D : Tower R} {r : Restriction C D} {U₀ : Opens Y} {basis : Tests U₀}
variable {q n m : ℕ} {P : Columns (C.X (n+1)) U J}


def NuclearEstimates (r : Restriction C D) (basis : Tests U₀) (p : Y) (m : ℕ) : Prop :=
  ∀ {n : ℕ} {U : Opens Y} {J : Type} {P : Columns (C.X (n+1)) U J},
    Tail r basis m n P → p ∈ U →
    ∃ (V : Opens Y) (i : V ≤ U), p ∈ V ∧ basis.good V ∧
      NuclearCriterion basis.good (r.comm n) (D.sq' n) P i p

theorem NuclearEstimates.estimates (a : NuclearEstimates r basis p m) (c : Comparison r basis) :
    Estimates r basis p m := by
  intro n U J P h hp
  obtain ⟨V,i,hv,hg,hs⟩ := a h hp
  exact hs.approx (cone_hit (r.comm n) h.compatible
    (c n (i.trans h.le) hg).1 (c (n+1) (i.trans h.le) hg).2 (D.sq' n))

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
def PairCover.NuclearBound (C : PairCover A f p) (g : Map A B f)
    (M : SheafOfModules.{0} A.R) : Prop :=
  ∃ basis : Tests C.base,
    (∀ V, basis.good V → SteinOpen B V) ∧ NuclearEstimates (C.reduction g M) basis p C.s.card

variable [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem of_nuclear (g : Map A B f) (b : Atlas B) (hM : Coherent A.R M)
    (h : ∀ y : Y, ∃ C : PairCover A f y, C.NuclearBound g M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  apply of_estimates g b hM _ q
  intro y
  obtain ⟨C,basis,hb,e⟩ := h y
  exact ⟨C,basis,hb,e.estimates (C.compare g hM hb)⟩

end Oka.Grauert
