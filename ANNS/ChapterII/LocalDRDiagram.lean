module

public import ANNS.ChapterII.LocalDRTerm

/-! # ANNS II.3.65, II.3.73. From local primitives to stalkwise exactness. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

/-- All action data are termwise. In particular no smooth linearity of d is required. -/
structure Diagram (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TopCat.{0}) [ChartedSpace E X] where
  P : ℕ → LinearOpenPresheaf.{0,0} X
  w : ∀ n, Weights E (P n)
  d : ∀ n, LinearOpenPresheaf.Hom (P n) (P (n+1))
  square : ∀ n U (s : (P n).obj U), (d (n+1)).component U ((d n).component U s) = 0

namespace Diagram

variable (D : Diagram E X)

def K : CochainComplex (SheafOfModules.{0} (Coeff X)) ℕ :=
  CochainComplex.of (fun n ↦ (D.w n).term)
    (fun n ↦ (D.w n).map (D.w (n+1)) (D.d n)) (fun n ↦ by
       apply SheafOfModules.hom_ext
       apply PresheafOfModules.hom_ext
       intro U
       exact ConcreteCategory.hom_ext _ _ (D.square n U.unop))

theorem K_d (n : ℕ) :
    D.K.d n (n+1) = (D.w n).map (D.w (n+1)) (D.d n) :=
  CochainComplex.of_d (fun n ↦ (D.w n).term)
    (fun n ↦ (D.w n).map (D.w (n+1)) (D.d n)) n

abbrev H0 := kernel (D.K.d 0 1)
abbrev ι : D.H0 ⟶ D.K.X 0 := kernel.ι _

theorem exact₀ : ExactPair D.ι (D.K.d 0 1) :=
  ⟨kernel.condition _,ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)⟩

def Primitives : Prop :=
  ∀ (n : ℕ) (U : Opens X) (x : X), x ∈ U →
    ∀ s : (D.P (n+1)).obj U, (D.d (n+1)).component U s = 0 →
      ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U) (t : (D.P n).obj V),
        (D.d n).component V t = (D.P (n+1)).restriction V U i s

end Diagram

section Stalk

variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {A B C : SheafOfModules.{0} R}

omit [T2Space X] [SigmaCompactSpace X] in
theorem stalk_lift (f : A ⟶ B) (g : B ⟶ C)
    (h : ∀ (U : Opens X) (x : X), x ∈ U → ∀ s : Sec R B U, g.val.app (op U) s = 0 →
      ∃ (V : Opens X) (_ : x ∈ V) (i : V ≤ U) (t : Sec R A V),
        f.val.app (op V) t = B.val.map (homOfLE i).op s)
    (x : X) (s : stalkObj R x B) (hs : (stalkMap R x g).hom s = 0) :
    ∃ t, (stalkMap R x f).hom t = s := by
  obtain ⟨U,hx,b,rfl⟩ := TopCat.Presheaf.exists_germ_eq B.val.presheaf (x := x) s
  change (stalkMap R x g).hom (germAt R B b x hx) = 0 at hs
  rw [germAt,stalkMap_germ] at hs
  obtain ⟨W,hw,i,j,he⟩ := TopCat.Presheaf.germ_eq C.val.presheaf x hx hx
    (g.val.app (op U) b) (0 : Sec R C U) (hs.trans (map_zero _).symm)
  have hz : g.val.app (op W) (B.val.map i.op b) = 0 := by
    exact (ConcreteCategory.congr_hom (g.val.naturality i.op) b).trans
      (he.trans (map_zero _))
  obtain ⟨V,hv,k,t,ht⟩ := h W x hw _ hz
  refine ⟨germAt R A t x hv,?_⟩
  rw [germAt,stalkMap_germ,ht]
  exact (germ_res R B (homOfLE k) _ x hv).trans (germ_res R B i b x hw)

end Stalk

namespace Diagram

variable (D : Diagram E X)

theorem resolution (h : D.Primitives) :
    LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K D.ι where
  terms n := ⟨(D.w n).smoothSheaf,⟨Iso.refl _⟩⟩
  mono := (mono_iff_injective_stalkMap _).mp inferInstance
  augmentation := D.exact₀.1
  first x := (ShortComplex.moduleCat_exact_iff _).mp
    ((exact_iff_stalkFunctor_map_exact _).mp D.exact₀.2 x)
  primitive n := by
    rw [K_d,K_d]
    exact stalk_lift _ _ (h n)

end Diagram

end ANNS.ChapterII.LocalDeRham
