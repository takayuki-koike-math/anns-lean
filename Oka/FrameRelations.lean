module

public import Oka.PerfectVariation
public import Oka.GrauertCycles
public import Oka.GrauertSchwartz
public import Oka.GrauertDescent
public import Oka.AnalyticRelators

/-! Coefficients which lift in a cone are obtained from two finite systems of relations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T O : Opens Y} {p : Y} {I J L K : Type}
variable {M N A B D E : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D} {e : D ⟶ E}
variable {P : Columns D U J} {i : V ≤ U} {Q : Columns B V P.I}

def Admissible (d : B ⟶ D) (P : Columns D U J) (i : V ≤ U) (a : Row R P.I V) : Prop :=
  mix P.m i a = 0 ∧ lifts d (lin P.s i a)

theorem admissible_mix (H : Model d e N O) (u : U ≤ O) (r : Compatible e P)
    [Fintype I] {G : I → Row R P.I V} (hG : ∀ l, mix P.m i (G l) = 0)
    (k : W ≤ V) (a : Row R I W) :
    Admissible d P (k.trans i) (mix G k a) ↔
      Equation N (fun l => H.cl (i.trans u) (lin P.s i (G l)) (r i _ (hG l))) k a := by
  have he : mix P.m (k.trans i) (mix G k a) = 0 := by
    rw [mix_mix _ _ i,show (fun l => mix P.m i (G l)) = 0 from funext hG]
    funext j
    simp [mix]
  have hz := r _ _ he
  rw [lin_mix _ _ i] at hz
  unfold Admissible
  rw [and_iff_right he,lin_mix _ _ i,← H.exact (k.trans (i.trans u)) _ hz,
    H.sum _ _ (fun l => r i _ (hG l))]
  rfl

theorem admissible_solved [Fintype J] (hr : Coherent R (SheafOfModules.unit R))
    (H : Model d e N O) (hn : Coherent R N) (u : U ≤ O) (r : Compatible e P)
    (hp : p ∈ U) :
    Solved R U p P.I (fun i a => Admissible d P i a) := by
  obtain ⟨V,i,hv,I,fI,G,hG,g⟩ := syzygies hr P.m hp
  let s := fun l => H.cl (i.trans u) (lin P.s i (G l)) (r i _ (hG l))
  obtain ⟨W,j,hw,L,fL,t,ht,gen⟩ := LocalRank.relators hn s hv
  refine ⟨W,j.trans i,hw,L,fL,fun l => mix G j (t l),
    fun l => (admissible_mix H u r hG j _).mpr (ht l),?_⟩
  intro T k a h q hq
  obtain ⟨Z,l,hz,c,hc⟩ := g T (k.trans j) a h.1 q hq
  have ec : mix G (l.trans (k.trans j)) c = cut l a := funext hc
  have hd : Equation N s (l.trans (k.trans j)) c := by
    apply (admissible_mix H u r hG _ _).mp
    rw [ec]
    constructor
    · rw [← mix_cut _ (k.trans (j.trans i)),h.1]
      funext m
      simp [cut]
    · rw [← lin_cut _ (k.trans (j.trans i))]
      intro x hx
      obtain ⟨X,m,hx',y,hy⟩ := h.2 x (l hx)
      exact ⟨Z ⊓ X,inf_le_left,⟨hx,hx'⟩,rst B inf_le_right y,by
        rw [action_res,hy,rst_rst,rst_rst]⟩
  obtain ⟨X,m,hx,b,hb⟩ := gen Z (l.trans k) c hd q hz
  have eb : mix t (m.trans (l.trans k)) b = cut m c := funext hb
  have eq : mix (fun l => mix G j (t l)) ((m.trans l).trans k) b = cut (m.trans l) a := by
    rw [← mix_mix t G j,eb,← mix_cut _ (l.trans (k.trans j)),ec,cut_cut]
  exact ⟨X,m.trans l,hx,b,congrFun eq⟩
end Oka.Grauert.Perfect
