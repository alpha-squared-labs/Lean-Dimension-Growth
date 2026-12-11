/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalZeroCentre
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SymmetricPrincipalMinor
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The two normal endpoints at zero barycentre lie on the same displacement
line. Principal charts and active radical shifts may therefore vary with the
displacement, with a bound depending only on the tangent dimension. -/

public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open MovingRadical Pencil.ZeroCentre RegularRadical

/-- On the prescribed radial endpoint set, each displacement either has a
rank-five member or a radical output that rules out stationary tangent shifts. -/
theorem pencilZeroCentre_rankOrActive (m : ℕ) (seven : 7≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)), F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (M : Vec k 2 → Prop), (∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t) →
    (∀ t,M t → 5≤(P.matrix t).rank ∨ ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ zeroOn ψ F M (front z) (back z)) A B := by
  classical
  let ι := (s : Fin (m+1)) × (Fin s.val ↪ Fin m)
  obtain ⟨b,charts⟩ := MovingRadical.zeroCentre_fitsFifth m seven
  obtain ⟨d,nonstat⟩ := nonstationaryZero_fitsFifth m seven
  refine ⟨2+5*Fintype.card ι,d+b*Fintype.card ι,?_⟩
  intro k _ _ _ _ card P F hom model M radial enough ψ nt
  let R (U : Vec k 2 → Prop) := ∀ (c : k), c≠0 → ∀ t, U (c • t) ↔ U t
  let G (U : Vec k 2 → Prop) (z : Vec k ((m+2)+(m+2))) := zeroOn ψ F U (front z) (back z)
  let good (i : ι) (t : Vec k 2) := 5 ≤ (i.1 : ℕ) ∧ ((P.matrix t).submatrix i.2 i.2).det≠0
  let active (t : Vec k 2) := ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0
  have rad (i : ι) : R (good i) := by
    intro c nc t
    simp [good,P.matrix_smul,submatrix_smul,nc]
  have formula (U : Vec k 2 → Prop) (ru : R U) (z : Vec k ((m+2)+(m+2))) :=
    zeroPieceOn_formula (by omega : 2≤m) ψ nt hom P model U ru (front z) (back z)
  have partition (D : Finset ι) (U : Vec k 2 → Prop) (ru : R U)
      (cover : ∀ t,U t → active t ∨ ∃ i∈D,good i t) :
      fitsFifth (G U) ((2+5*D.card : ℕ):ℝ) (d+b*D.card) := by
    induction D using Finset.induction_on generalizing U with
    | empty =>
      simp only [card_empty,mul_zero,add_zero]
      refine (nonstat k F hom P model U ru ψ nt).of_norm_le ?_
      intro z
      by_cases stat : front (m:=m) (n:=2) (gradientAt F (front z))=0
      · have off : ¬U (back (m:=m) (n:=2) (front z)) := by
          intro on
          obtain ⟨a,ha,live⟩ := (cover _ on).resolve_right (by simp)
          exact activeGradient P F hom model (front z) a ha live stat
        have gone : G U z=0 := (formula U ru z).trans (ite_eq_right off)
        simp [stat,gone]
      · simp [G,stat]
    | insert i D fresh ih =>
      let L (t : Vec k 2) := U t ∧ ¬good i t
      let H (t : Vec k 2) := U t ∧ good i t
      have rl : R L := fun c nc t ↦ and_congr (ru c nc t) (not_congr (rad i c nc t))
      have rh : R H := fun c nc t ↦ and_congr (ru c nc t) (rad i c nc t)
      have lo := ih L rl (by
        intro t ht
        rcases cover t ht.1 with ha | ⟨j,hj,gj⟩
        · exact Or.inl ha
        rcases mem_insert.mp hj with rfl | hj
        · exact (ht.2 gj).elim
        · exact Or.inr ⟨j,hj,gj⟩)
      have hi := charts k card P F hom model (i.1 : ℕ) i.2 H rh (fun _ ht ↦ ht.2.2) (fun small ↦
        ⟨0,P.commonRadical.zero_mem,fun _ ht ↦ (Nat.not_lt.mpr ht.2.1 small).elim⟩) ψ nt
      have sum := fitsFifth_add (Nat.cast_nonneg (2+5*D.card)) (by norm_num : (0:ℝ)≤5) lo hi
      have eq : G U=fun z ↦ G L z+G H z := by
        funext z
        change zeroOn ψ F U _ _=zeroOn ψ F L _ _+zeroOn ψ F H _ _
        rw [show zeroOn ψ F U (front z) (back z)=_ from formula U ru z,
          show zeroOn ψ F L (front z) (back z)=_ from formula L rl z,
          show zeroOn ψ F H (front z) (back z)=_ from formula H rh z]
        by_cases on : U (back (m:=m) (n:=2) (front z)) <;>
          by_cases test : good i (back (m:=m) (n:=2) (front z)) <;> simp [L,H,on,test]
      rw [eq,card_insert_of_notMem fresh,Nat.mul_add,Nat.mul_add]
      simpa only [G,Nat.mul_one,Nat.cast_add,Nat.cast_ofNat,add_assoc] using sum
  apply partition univ M radial
  intro t ht
  rcases enough t ht with high | ha
  · let s := (P.matrix t).rank
    have bound : s≤m := (P.matrix t).rank_le_card_width.trans_eq (Fintype.card_fin m)
    obtain ⟨I,unit⟩ := symmetric_principalMinor (P.matrix t) ((P.sym₀.smul _).add (P.sym₁.smul _)) s rfl
    exact Or.inr ⟨⟨⟨s,by omega⟩,I⟩,mem_univ _,high,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit)⟩
  · exact Or.inl ha

end DimensionGrowth
