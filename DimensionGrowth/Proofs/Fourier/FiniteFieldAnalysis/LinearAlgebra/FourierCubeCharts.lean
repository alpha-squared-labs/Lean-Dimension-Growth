/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
/-! Combining finitely many projective coordinate charts over the same field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (K : Type) [Field K]
local notation "P" n => (fourierGluedCube K n)
local notation "b" => (projectiveLine K ↘ Spec (.of K))

/-- Joining the coordinate lists represents the fibre product of the two cubes. -/
theorem fourierGluedCube_add (m n : ℕ) :
    ∃ (a : (P (m+n)).Xbar ⟶ (P m).Xbar) (b' : (P (m+n)).Xbar ⟶ (P n).Xbar),
      IsPullback a b' (P m).p (P n).p ∧ a ≫ (P m).p = (P (m+n)).p := by
  induction n with
  | zero =>
    let q := (P 0).p
    have : IsIso q := inferInstanceAs (IsIso (𝔸(Fin 0; Spec (.of K)) ↘ Spec (.of K)))
    refine ⟨𝟙 _,(P m).p ≫ inv q,?_,Category.id_comp _⟩
    change IsPullback (𝟙 _) ((P m).p ≫ inv q) (P m).p q
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  | succ n ih =>
    obtain ⟨a,j,H,base⟩ := ih
    let p := (P (m+n)).p
    let q := (P n).p
    let u := pullback.fst p (b)
    let v := pullback.snd p (b)
    have jq : j ≫ q = p := H.w.symm.trans base
    let w := pullback.lift (u ≫ j) v (by rw [Category.assoc,jq]; exact pullback.condition : _ ≫ q = _ ≫ (b))
    have sq : IsPullback w u (pullback.fst q (b)) j := by
      apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q (b)).flip
      rw [show w ≫ _ = v from pullback.lift_snd _ _ _,jq]
      exact (IsPullback.of_hasPullback p (b)).flip
    exact ⟨u ≫ a,w,sq.flip.paste_horiz H,by rw [Category.assoc,base]; rfl⟩

/-- A finite list of maps into cubes admits a simultaneous map into one cube,
with the original maps recovered by coordinate projections. -/
theorem fourierGluedCube_simultaneous {U : Scheme.{0}} (p : U ⟶ Spec (.of K)) {I : Type}
    (d : I → ℕ) (j : ∀ i, U ⟶ (P (d i)).Xbar) (hj : ∀ i, j i ≫ (P (d i)).p = p) (l : List I) :
    ∃ (n : ℕ) (a : U ⟶ (P n).Xbar), a ≫ (P n).p = p ∧
      ∀ i ∈ l, ∃ r : (P n).Xbar ⟶ (P (d i)).Xbar, r ≫ (P (d i)).p = (P n).p ∧ a ≫ r = j i := by
  induction l with
  | nil =>
    let q := (P 0).p
    have : IsIso q := inferInstanceAs (IsIso (𝔸(Fin 0; Spec (.of K)) ↘ Spec (.of K)))
    exact ⟨0,p ≫ inv q,by change (p ≫ inv q) ≫ q = p; simp,by simp⟩
  | cons i l ih =>
    obtain ⟨m,a,base,proj⟩ := ih
    obtain ⟨x,y,H,hx⟩ := fourierGluedCube_add K m (d i)
    let u := H.lift a (j i) (base.trans (hj i).symm)
    have ux : u ≫ x = a := H.lift_fst _ _ _
    have uy : u ≫ y = j i := H.lift_snd _ _ _
    refine ⟨m+d i,u,by rw [← hx,← Category.assoc,ux,base],?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hl
    · exact ⟨y,H.w.symm.trans hx,uy⟩
    · obtain ⟨z,hz,az⟩ := proj t hl
      exact ⟨x ≫ z,by rw [Category.assoc,hz,hx],by rw [← Category.assoc,ux,az]⟩

theorem fourierAffine_cubeImmersion {X : Scheme.{0}} [IsAffine X] (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] :
    ∃ (n : ℕ) (j : X ⟶ (P n).Xbar), IsImmersion j ∧ j ≫ (P n).p = p := by
  obtain ⟨n,i,_,fac⟩ := exists_isClosedImmersion_affineSpace p
  let S := Spec (.of K)
  let u := AffineSpace.reindex (ULift.up : Fin n → ULift.{0} (Fin n)) S
  let v := AffineSpace.reindex (ULift.down : ULift.{0} (Fin n) → Fin n) S
  have : IsIso u := ⟨⟨v,by apply AffineSpace.hom_ext <;> simp [u,v],by apply AffineSpace.hom_ext <;> simp [u,v]⟩⟩
  refine ⟨n,i ≫ u ≫ (P n).j,by infer_instance,?_⟩
  rw [Category.assoc,Category.assoc,show (P n).j ≫ (P n).p = _ from (P n).obj.ι_π,AffineSpace.reindex_over]
  exact fac

end DimensionGrowth
