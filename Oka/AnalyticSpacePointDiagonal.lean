module

public import Oka.AnalyticSpacePointFree
public import Oka.AnalyticSpaceLerayDiagonal

/-! On the analytic point a binary sum has the expected stalk, and diagonal sums give products indexed by Fin (n+1). -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace PointModule
variable {M N P : SheafOfModules.{0} pt.R}

open LeraySplitting

theorem eval_zero (p : pt) (x : G pt.scalars M p) :
    morph pt.scalars p (0 : M ⟶ N) x = 0 :=
  (evaluate (N := N) p x).map_zero

theorem eval_add (p : pt) (a b : M ⟶ N) (x : G pt.scalars M p) :
    morph pt.scalars p (a + b) x = morph pt.scalars p a x + morph pt.scalars p b x :=
  (evaluate p x).map_add a b

def pair (M N : SheafOfModules.{0} pt.R) (p : pt) :
    G pt.scalars (M ⊞ N) p ≃ₗ[ℂ] G pt.scalars M p × G pt.scalars N p where
  toFun x := (morph pt.scalars p biprod.fst x,morph pt.scalars p biprod.snd x)
  invFun x := morph pt.scalars p biprod.inl x.1 + morph pt.scalars p biprod.inr x.2
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_smul' z x := Prod.ext (map_smul _ z x) (map_smul _ z x)
  left_inv x := by
    dsimp only
    rw [← ComplexStalk.comp,← ComplexStalk.comp,← eval_add,biprod.total,ComplexStalk.id]
  right_inv x := by
    apply Prod.ext
    · dsimp only
      rw [map_add,← ComplexStalk.comp,← ComplexStalk.comp,biprod.inl_fst,biprod.inr_fst,
        ComplexStalk.id,eval_zero,add_zero]
    · dsimp only
      rw [map_add,← ComplexStalk.comp,← ComplexStalk.comp,biprod.inl_snd,biprod.inr_snd,
        ComplexStalk.id,eval_zero,zero_add]

def cons {n : ℕ} (F : Fin (n+1) → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] :
    (F 0 × ((i : Fin n) → F i.succ)) ≃ₗ[ℂ] ((i : Fin (n+1)) → F i) :=
  { Fin.consEquiv F with
    map_add' := fun _ _ => funext (Fin.cases rfl (fun _ => by simp))
    map_smul' := fun _ _ => funext (Fin.cases rfl (fun _ => by simp)) }

def single (E : Type) [AddCommGroup E] [Module ℂ E] : E ≃ₗ[ℂ] (Fin 1 → E) where
  toFun x _ := x
  invFun u := u 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim 0 i)

def components (p : pt) (F : ℕ → ℕ → SheafOfModules.{0} pt.R) :
    ∀ r : ℕ, G pt.scalars (diagonal F r) p ≃ₗ[ℂ]
      ((i : Fin (r+1)) → G pt.scalars (F (r-i.val) i.val) p)
  | 0 => (single (G pt.scalars (F 0 0) p)).trans
      (LinearEquiv.piCongrRight fun i : Fin 1 => by
        rw [Subsingleton.elim i 0]
        exact LinearEquiv.refl _ _)
  | n+1 => by
      let d := components p (fun k l => F k (l+1)) n
      let A := F (n+1) 0
      let B := diagonal (fun k l => F k (l+1)) n
      let E := fun i : Fin (n+1+1) => G pt.scalars (F (n+1-i.val) i.val) p
      let t (i : Fin (n+1)) : G pt.scalars (F (n-i.val) (i.val+1)) p ≃ₗ[ℂ] E i.succ := by
        exact FibreStalk.via pt.scalars p (eqToIso (congrArg (fun a => F a (i.val+1))
          (show n-i.val = n+1-(i.val+1) by omega)))
      let c := d.trans (LinearEquiv.piCongrRight t)
      exact ((pair A B p).trans (LinearEquiv.prodCongr (LinearEquiv.refl ℂ (E 0)) c)).trans
        (cons E)
end PointModule
end Oka.Grauert.AnalyticSpace
