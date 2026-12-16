module

public import Oka.CutContinuity
public import Oka.NormalRestriction

/-! Coordinate evaluation on sections, rows and augmented cycles. The formulas commute with the horizontal differential. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}
variable {M N L M' N' : SheafOfModules.{0} A.R}
variable {b : L ⟶ M} {d : M ⟶ N} {d' : M' ⟶ N'}
variable {r : M ⟶ M'} {t : N ⟶ N'}
variable {i : V ≤ U} {P : Columns N U J}


def axis {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module (Coeff A.R V) E]
    [Module (Coeff A.R W) F] (f : E →+ F) (s : Coeff A.R V) (k : W ≤ V) : Axis E F where
  coord := {
    toFun := fun x => s • x
    map_zero' := smul_zero _
    map_add' := fun _ _ => smul_add _ _ _ }
  term n := {
    toFun := fun x => (ρ A.R k s ^ n) • f x
    map_zero' := by simp
    map_add' := fun _ _ => by simp [smul_add] }

abbrev coeffAxis (s : Coeff A.R V) (k : W ≤ V) :=
  axis (ρ A.R k).toAddMonoidHom s k

abbrev termAxis (M : SheafOfModules.{0} A.R) (s : Coeff A.R V) (k : W ≤ V) :=
  axis (rest M k) s k

def pairAxis (M : SheafOfModules.{0} A.R) (I : Type) (s : Coeff A.R V) (k : W ≤ V) :=
  (termAxis M s k).prod ((coeffAxis s k).pi I)

abbrev zAxis (d : M ⟶ N) (P : Columns N U J) (i : V ≤ U) (s : Coeff A.R V) (k : W ≤ V) :=
  axis (zcutHom (d := d) P i k) s k

variable {s : Coeff A.R V} {k : W ≤ V}
variable (H : Scalars sm) (B : Profile sm V (Sec M V)) (C : Profile sm V (Sec N V))

theorem delta_arrow [Fintype J] (hc : B.S.cont C.S (action d V)) :
    Arrow (augment H B P.I).S (augment H C J).S
      (pairAxis M P.I s k) (pairAxis N J s k) (delta d P i).toAddMonoidHom where
  cont := cont_delta H B C hc P i
  linear := Profile.lin _ _ (delta d P i)
  comm := fun x => map_smul (delta d P i) s x

theorem delta_term (n : ℕ) (x : Pair (A := A) M P.I V) :
    (delta d P (k.trans i)).toAddMonoidHom ((pairAxis M P.I s k).term n x) =
      (pairAxis N J s k).term n ((delta d P i).toAddMonoidHom x) := by
  change delta d P (k.trans i) (ρ A.R k s ^ n • trim (A := A) k M P.I x) =
    ρ A.R k s ^ n • trim (A := A) k N J (delta d P i x)
  rw [map_smul,delta_trim]

theorem graph_pair [Fintype I] {B' : Profile sm W (Sec M W)}
    (h : Graph B.S B'.S (termAxis M s k))
    (f : Graph (H.R V).S (H.R W).S (coeffAxis s k)) :
    Graph (augment H B I).S (augment H B' I).S (pairAxis M I s k) :=
  h.prod (f.pi I)

theorem graph_sub [Fintype J] (hc : B.S.cont C.S (action d V))
    (B' : Profile sm W (Sec M W)) (C' : Profile sm W (Sec N W))
    (hc' : B'.S.cont C'.S (action d W))
    (lift : ∀ y : ℕ → Pair (A := A) M P.I W, (augment H B' P.I).S.zero y →
      (∀ j, delta d P (k.trans i) (y j) = 0) → ∃ x,
        (augment H B P.I).S.rapid x ∧ Eval (augment H B' P.I).S (pairAxis M P.I s k) x y ∧
        ∀ p, delta d P i (x p) = 0)
    (y : ℕ → Z d P (k.trans i)) (hy : (zProfile H B' C' hc' P (k.trans i)).S.zero y) :
    ∃ x, (zProfile H B C hc P i).S.rapid x ∧
      Eval (zProfile H B' C' hc' P (k.trans i)).S (zAxis d P i s k) x y := by
  let _ := (augment H B P.I).S.metric
  let _ := (augment H B' P.I).S.metric
  obtain ⟨x,hx,he,hz⟩ := lift (fun j => (y j).val) (tendsto_subtype_rng.mp hy)
    (fun j => (delta_zero _).mpr (y j).property)
  let z : Grid → Z d P i := fun p => ⟨x p,(delta_zero _).mp (hz p)⟩
  refine ⟨z,fun r hr hl => tendsto_subtype_rng.mpr (hx r hr hl),?_⟩
  intro j
  apply tendsto_subtype_rng.mpr
  have hs (t : Finset ℕ) :
      (∑ n ∈ t, (zAxis d P i s k).term n (z (j,n))).val =
      ∑ n ∈ t, (pairAxis M P.I s k).term n (x (j,n)) := by
    rw [Submodule.coe_sum]
    rfl
  simp only [hs]
  exact he j

end Oka.Grauert.Cut
