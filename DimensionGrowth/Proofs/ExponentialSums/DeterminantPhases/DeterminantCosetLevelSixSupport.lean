/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetGeometricFrame
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelSixLine
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTwoSidedAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport

/-! The dense part of the level-six row in the original rational
coordinates. Its entire contribution lives on a linear subspace of
dimension at most four over the algebraic closure. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

/-- Dense level-six lines are confined to a fixed linear space in the
original sixteen coordinates. All other lifts contribute at most
three terms, regardless of the size of the residue field. -/
theorem determinantCoset_levelSixSupport [NeZero (2:E)] [NeZero (3:E)] (F : Poly k 8)
    (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3) (model : matrixPresentation F U N)
    (rank : 2≤N.rank) (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ T : Submodule (Alg k) (Vec (Alg k) (8+8)), complexity (T : Set (Vec (Alg k) (8+8))) 34 ∧
      codimAtLeast (T : Set (Vec (Alg k) (8+8))) 12 ∧ ∀ (z : Vec k (8+8)) (A : Mat E 3), front z≠(0 : Vec k 8) →
      (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
      let S := Finset.univ.filter (fun t : k ↦ detExceptional 6 (U (front z)) (A+t • N))
      S.card≤3 ∨ (S=Finset.univ ∧ extendVec (algebraMap k (Alg k)) z∈T) := by
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at rank; omega
  obtain ⟨φ,V,inj,base,orth,dual⟩ := determinantSection_traceTransport F U N model nz degree
  let L : Mat (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 8 := {
    toFun := fun A i ↦ (A*V (Pi.single i 1)).trace
    map_add' := by intro A B; funext i; simp [add_mul]
    map_smul' := by intro c A; funext i; simp }
  have zero : L (N.map φ)=0 := funext fun i ↦ orth (Pi.single i 1)
  have high : 2≤(N.map φ).rank := rank.trans_eq (determinantFrame_rankMap φ.toRingHom N).symm
  obtain ⟨P,dim,includes⟩ := determinantCoset_denseSixSubspace V inj L (N.map φ) high zero
  have codim : codimAtLeast (P : Set (Vec (Alg k) (8+8))) 12 := by
    refine Or.inr ⟨by decide,?_⟩
    rw [subspace_affineDim]
    exact_mod_cast dim
  refine ⟨P,quadricZeroCentre_linearSpace_complexity P,codim,fun z A nonzero trace ↦ ?_⟩
  let h : Vec k 8 := front z
  let H := U h
  have inside : (N*H).trace=0 := by
    have member : U h∈Set.range U := ⟨h,rfl⟩
    rw [model.2.1] at member
    exact member.2
  have classify := determinantCoset_levelSixLine (k:=k) H A N rank inside
  by_cases dense : H.det=0 ∧ N*H=0 ∧ H*N=0 ∧ A*H=0 ∧ H*A=0
  · simp only [dense] at classify
    refine Or.inr ⟨classify,?_⟩
    let ι := algebraMap k (Alg k)
    have nzExt : extendVec ι h≠0 := by
      intro van
      exact nonzero (funext fun i ↦ ι.injective ((congrFun van i).trans (map_zero ι).symm))
    have product (M B : Mat E 3) (mb : M*B=0) : M.map φ*B.map φ=0 := by
      have after : (M*B).map φ=M.map φ*B.map φ := by ext i j; exact φ.toRingHom.map_matrix_mul M B i j
      rw [←after,mb]
      ext i j
      exact φ.map_zero
    have hz := base h
    have cover := includes (extendVec ι h) (A.map φ) nzExt (hz ▸ product _ _ dense.2.1)
      (hz ▸ product _ _ dense.2.2.1) (hz ▸ product _ _ dense.2.2.2.1) (hz ▸ product _ _ dense.2.2.2.2)
    have tail : L (A.map φ)=extendVec ι (back z : Vec k 8) := by
      funext i
      have test := dual (back z) A trace (Pi.single i 1)
      change _=extendVec ι (back z) ⬝ᵥ Pi.single i 1 at test
      change (A.map φ*V (Pi.single i 1)).trace=_
      simpa only [dotProduct_single,mul_one] using test
    rw [tail] at cover
    exact (show Fin.append (extendVec ι h) (extendVec ι (back z : Vec k 8))=extendVec ι z from
      @Fin.append_castAdd_natAdd 8 8 (Alg k) (extendVec ι z)) ▸ cover
  · simp only [dense,ite_false] at classify
    exact Or.inl classify

/-- The numerical weights attached to the two cases. The first
indicator records that at least one actual rational lift exists. -/
theorem determinantCoset_levelSixWeight (S : Finset k) (onDenseSupport : Prop) [Decidable onDenseSupport]
    (cases : S.card≤3 ∨ (S=Finset.univ ∧ onDenseSupport)) :
    (S.card : ℝ)*residueSize k^6/residueSize k ≤
      (if S.Nonempty then 3*residueSize k^5 else 0)+(if onDenseSupport then residueSize k^6 else 0) := by
  let q := residueSize k
  have qpos : (0:ℝ)<q := Nat.cast_pos.mpr Fintype.card_pos
  have denseNonneg : 0≤(if onDenseSupport then q^6 else 0) := by split_ifs <;> positivity
  have finiteNonneg : 0≤(if S.Nonempty then 3*q^5 else 0) := by split_ifs <;> positivity
  change (S.card : ℝ)*q^6/q≤(if S.Nonempty then 3*q^5 else 0)+(if onDenseSupport then q^6 else 0)
  rcases cases with small|⟨full,on⟩
  · by_cases hit : S.Nonempty
    · simp only [hit,ite_true]
      have fin : (S.card : ℝ)*q^6/q=(S.card : ℝ)*q^5 := by field_simp
      rw [fin]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (by positivity)) denseNonneg
    · have card : S.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hit)
      simp only [hit,ite_false,card,Nat.cast_zero,zero_mul,zero_div,zero_add]
      exact denseNonneg
  · have card : (S.card : ℝ)=q := by rw [full,Finset.card_univ]; rfl
    rw [card,mul_div_cancel_left₀ _ qpos.ne']
    simpa only [on,ite_true] using (le_add_of_nonneg_left finiteNonneg : q^6≤_+q^6)

end DimensionGrowth
