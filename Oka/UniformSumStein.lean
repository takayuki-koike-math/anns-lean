module

public import Oka.UniformSum

/-! On a Stein open, the stalk of the sum is spanned by the sections of all summands, and locally by finitely many of those sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)

variable (K : T → M.Submodule)

abbrev Entries (U : Opens X) := Σ t : T, Sec (K t).toSheafOfModules U

def entries (U : Opens X) (t : Entries K U) : Sec M U :=
  action (K t.1).ι U t.2

theorem entry_mem (U : Opens X) (t : Entries K U) :
    entries K U t ∈ (K t.1).obj (op U) :=
  (show (K t.1).obj (op U) from t.2).property

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (h : ∀ t, Coherent R (K t).toSheafOfModules)
include D h

theorem sum_stein (H : SteinOpen A U) (hp : p ∈ U) :
    stalkImage c (⨆ t, K t) p = familyAt c (entries K U) hp := by
  let _ := structureAt c M p
  rw [sum_stalk]
  apply le_antisymm
  · apply iSup_le
    intro t
    rw [stalkImage_stein D c _ H (h t) hp]
    apply Submodule.span_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨t,v⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.mem_iSup_of_mem i.1 (into c (K i.1) _ (entry_mem K U i) hp)

variable (a : Atlas A) (hM : Coherent R M)
include a hM in
theorem local_entries (p : X) :
    ∃ (U : Opens X) (V : Opens X) (i : V ≤ U), p ∈ V ∧
      ∃ F : Finset (Entries K U), ∀ x (hx : x ∈ V),
        stalkImage c (⨆ t, K t) x =
          familyAt c (fun l : F => entries K U l.val) (i hx) := by
  obtain ⟨U,i,hp,H,_⟩ := bounded_stein a p (show p ∈ (⊤ : Opens X) from trivial)
  obtain ⟨F,V,j,hv,e⟩ := finite_near D c a (entries K U) hM hp
  exact ⟨U,V,j,hv,F,fun x hx => (sum_stein D c K h H (j hx)).trans (e x hx)⟩
end Oka.Grauert.Uniformity
