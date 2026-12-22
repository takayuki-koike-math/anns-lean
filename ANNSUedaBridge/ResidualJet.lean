module

public import ANNSUedaBridge.PanelRepresentatives
public import ANNSUedaBridge.PanelDivision

/-! # ANNS IV.2.27. Vanishing of the residual on a jet and stalkwise divisibility. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable {D : Panels C} {A : Cover C J Ω}
namespace Selection
variable (S : D.Selection A)

variable (u : D.cycles) (b : S.Vertices) (a d : S.val)

def residual (x : X) : ℂ :=
  lift (b a).val x - lift (u.val (S.idx a) (S.idx d)).val x - lift (b d).val x

theorem residual_at (x : X) (ha : x ∈ S.window a) (hd : x ∈ S.window d) :
    S.residual u b a d x =
      ev x ha (b a) - D.atPoint (S.idx a) (S.idx d) x (S.le a ha) (S.le d hd) u.val -
        ev x hd (b d) := by
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·) (value (b a) ha)
      (value (u.val (S.idx a) (S.idx d)) ⟨S.le a ha,S.le d hd⟩)) (value (b d) hd)

theorem residual_hol :
    ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ (S.residual u b a d)
      (S.window a ⊓ S.window d : Opens X) :=
  (((regular (b a)).mono inter_subset_left).sub
    ((regular (u.val (S.idx a) (S.idx d))).mono (inf_le_inf (S.le a) (S.le d)))).sub
      ((regular (b d)).mono inter_subset_right)

def Matches (n : ℕ) : Prop :=
  ∀ (p : C) (ha : p.val ∈ S.window a) (hd : p.val ∈ S.window d),
    projection n p (stalk (b a) p.val ha) =
      (D.finiteCycle u n).val (S.idx a) (S.idx d) p (S.le a ha) (S.le d hd) +
        projection n p (stalk (b d) p.val hd)

theorem matches_iff (n : ℕ) :
    S.Matches u b a d n ↔
    ∀ x ∈ C,∀ (hx : x ∈ S.window a ⊓ S.window d),
      Main.scalarPointGerm _ (S.window a ⊓ S.window d : Opens X).isOpen
        (S.residual u b a d) (S.residual_hol u b a d) x hx ∈ ideal C x ^ (n+1) := by
  have he (x : X) (hp : x ∈ C) (hx : x ∈ S.window a ⊓ S.window d) :
      (Main.scalarPointGerm _ (S.window a ⊓ S.window d : Opens X).isOpen
        (S.residual u b a d) (S.residual_hol u b a d) x hx ∈ ideal C x ^ (n+1)) ↔
      projection n (⟨x,hp⟩ : C) (stalk (b a) x hx.1) =
        (D.finiteCycle u n).val (S.idx a) (S.idx d) ⟨x,hp⟩ (S.le a hx.1) (S.le d hx.2) +
        projection n (⟨x,hp⟩ : C) (stalk (b d) x hx.2) := by
    let p : C := ⟨x,hp⟩
    change (stalk (b a) x hx.1 -
      stalk (u.val (S.idx a) (S.idx d)) x ⟨S.le a hx.1,S.le d hx.2⟩ -
        stalk (b d) x hx.2 ∈ ideal C x ^ (n+1)) ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add']
    rfl
  exact ⟨fun e x hp hx => (he x hp hx).mpr (e ⟨x,hp⟩ hx.1 hx.2),
    fun h p ha hd => (he _ p.property ⟨ha,hd⟩).mp (h _ p.property ⟨ha,hd⟩)⟩

end Selection
end Panels

end
end ANNS.ChapterIV.JetTopology
