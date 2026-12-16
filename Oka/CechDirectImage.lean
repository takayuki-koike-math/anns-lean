module

public import Oka.CechRepresentation

/-! The Čech calculation of the higher direct image on a Leray neighbourhood basis.
The covers can be taken only near one fibre. There is no global choice of cover. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
open Resolution
variable {q : ℕ} {J : InjectiveResolution M}



/-- The auxiliary basis need not be a basis outside the chosen neighbourhood. -/
def model (J : InjectiveResolution M) (q : ℕ) (basis : Tests P)
    (cover : pre f P ≤ l.toFinset.sup Ω)
    (ha : ∀ {D : Opens Y}, D ≤ P → basis.good D → Leray M Ω (pre f D) l) :
    Model ((tower σ M Ω l).d q) ((tower σ M Ω l).d (q+1)) (H σ J q) P where
  cl i x hx := action (π σ J q) _ (representative J ((pre_le f i).trans cover) x hx)
  onto := by
    intro D i s p hp
    obtain ⟨V,k,hv,z,hz⟩ := lift_class σ J q s p hp
    obtain ⟨W,j,hw,hg⟩ := basis.small (k.trans i) p hv
    obtain ⟨x,hx,he⟩ := link_backward σ J (q := q) (ha (j.trans (k.trans i)) hg)
      (upstairs σ _ W (rst _ j z))
    have hx' : Represents σ J x (rst _ j z) := he
    refine ⟨W,j.trans k,hw,x,hx,?_⟩
    refine ((represents J _ x hx).unique ((pre_le f ((j.trans k).trans i)).trans cover) hx').trans ?_
    rw [action_res,hz,rst_rst]
  res := by
    intro V W i k x hx hx'
    rw [← action_res]
    exact (represents J _ _ hx').unique ((pre_le f (k.trans i)).trans cover)
      ((represents J _ _ hx).restrict k)
  sum := by
    intro V W T fT i g hg k a h
    let v := (pre_le f i).trans cover
    let w := (pre_le f (k.trans i)).trans cover
    let z (j : T) := representative J v (g j) (hg j)
    have he : Represents σ J (lin g k a) (lin z k a) :=
      Represents.sum w (g := fun j => a j • rst _ k (g j))
        (z := fun j => a j • rst _ k (z j))
        (fun j => ((represents J v (g j) (hg j)).restrict k).smul (a j)) Finset.univ
    exact ((represents J w _ h).unique w he).trans (lin_act (π σ J q) z k a)
  boundary := by
    intro V i x y hx hy e
    let v := (pre_le f i).trans cover
    exact (represents J v x hx).class_eq v (represents J v y hy) e
  exact := by
    intro V i x hx
    let v := (pre_le f i).trans cover
    let z := representative J v x hx
    have e : Represents σ J x z := represents J v _ hx
    rw [quotient_zero]
    constructor
    · intro h p hp
      obtain ⟨W,k,hw,hb⟩ := h p hp
      obtain ⟨T,j,ht,hg⟩ := basis.small (k.trans i) p hw
      have hb' : Boundary J q (upstairs σ _ T (rst _ (j.trans k) z)) := by
        obtain ⟨y,hy⟩ := (boundary_iff σ (rst _ k z)).mp hb
        apply (boundary_iff σ _).mpr
        exact ⟨rst _ j y,by rw [action_res,hy,action_res,rst_rst,action_res]⟩
      obtain ⟨y,hy⟩ := (is_bdry σ J (rst _ (j.trans k) x)).mp
        (Link.coboundary (e.restrict (j.trans k)) (ha (j.trans (k.trans i)) hg) hb')
      exact ⟨T,j.trans k,ht,y,hy⟩
    · intro h p hp
      obtain ⟨W,k,hw,y,hy⟩ := h p hp
      exact ⟨W,k,hw,Link.boundary (e.restrict k) ((pre_le f (k.trans i)).trans cover)
        ((is_bdry σ J _).mpr ⟨y,hy⟩)⟩

def iso (J : InjectiveResolution M) (q : ℕ) :
    ((direct σ).rightDerived q).obj M ≅ H σ J q :=
  J.isoRightDerivedObj (direct σ) q ≪≫ compareHomology (K σ J) q

end Oka.Grauert.Cech
