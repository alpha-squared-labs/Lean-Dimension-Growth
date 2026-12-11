/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceCoordinates
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A universal integer polynomial detecting the determinant level-four
stratum. The Sylvester determinant is formed with fixed degrees three
and two, so it commutes with every specialization of the entries. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

def determinantLevelFourMask {R : Type} [CommRing R] (H A : Mat R 3) : R :=
  let p : Polynomial R := (A*H).charpoly
  A.det*H.det*Polynomial.resultant p (Polynomial.derivative p) 3 2

theorem determinantLevelFourMask_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (H A : Mat R 3) :
    φ (determinantLevelFourMask H A)=determinantLevelFourMask (H.map φ) (A.map φ) := by
  have product : (A*H).map φ=A.map φ*H.map φ := Matrix.ext fun i j ↦ φ.map_matrix_mul A H i j
  have cp : (A.map φ*H.map φ).charpoly=(A*H).charpoly.map φ := product ▸ Matrix.charpoly_map (A*H) φ
  let p : Polynomial R := (A*H).charpoly
  let q : Polynomial S := (A.map φ*H.map φ).charpoly
  have res : φ (p.resultant p.derivative 3 2)=q.resultant q.derivative 3 2 := by
    rw [show q=p.map φ from cp,Polynomial.derivative_map,Polynomial.resultant_map_map]
  simp only [determinantLevelFourMask,map_mul,RingHom.map_det,RingHom.mapMatrix_apply]
  exact congrArg (fun z ↦ (A.map φ).det*(H.map φ).det*z) res

private theorem ternaryDerivativeDegree {k : Type} [Field k] [NeZero (3:k)] (M : Mat k 3) :
    M.charpoly.derivative.natDegree=2 := by
  have d : M.charpoly.natDegree=3 := (M.charpoly_natDegree_eq_dim).trans (Fintype.card_fin 3)
  have regular : IsSMulRegular k M.charpoly.natDegree := by
    rw [d]
    intro a b eq
    exact mul_left_cancel₀ (NeZero.ne (3:k)) (by simpa only [nsmul_eq_mul,Nat.cast_ofNat] using eq)
  rw [Polynomial.natDegree_derivative_of_isSMulRegular regular,d]

theorem determinantLevelFourMask_of_exceptional {k : Type} [Field k] [NeZero (3:k)] (H A : Mat k 3)
    (exceptional : detExceptional 4 H A) : determinantLevelFourMask H A=0 := by
  rcases exceptional with det|squares
  · simp only [determinantLevelFourMask,det,zero_mul]
  let M := A*H
  have rd : M.charpoly.resultant M.charpoly.derivative=0 := Polynomial.resultant_eq_zero_iff.mpr
    ⟨Or.inl M.charpoly_monic.ne_zero,fun coprime ↦ squares (Polynomial.Separable.squarefree coprime)⟩
  have d : M.charpoly.natDegree=3 := (M.charpoly_natDegree_eq_dim).trans (Fintype.card_fin 3)
  change A.det*H.det*M.charpoly.resultant M.charpoly.derivative 3 2=0
  change M.charpoly.resultant M.charpoly.derivative M.charpoly.natDegree M.charpoly.derivative.natDegree=0 at rd
  rw [d,ternaryDerivativeDegree M] at rd
  rw [rd,mul_zero]

theorem determinantLevelFourMask_of_separable {k : Type} [Field k] [NeZero (3:k)] (H A : Mat k 3)
    (nd : A.det*H.det≠0) (simple : (A*H).charpoly.Separable) : determinantLevelFourMask H A≠0 := by
  let M := A*H
  apply mul_ne_zero nd
  change M.charpoly.resultant M.charpoly.derivative 3 2≠0
  have d : M.charpoly.natDegree=3 := (M.charpoly_natDegree_eq_dim).trans (Fintype.card_fin 3)
  have result := Polynomial.resultant_ne_zero M.charpoly M.charpoly.derivative simple
  change M.charpoly.resultant M.charpoly.derivative M.charpoly.natDegree M.charpoly.derivative.natDegree≠0 at result
  rwa [d,ternaryDerivativeDegree M] at result

/-- A single degree works for every field, for every number of
parameter coordinates, and for all affine-linear matrix entries. -/
theorem determinantLevelFourMask_degree :
    ∃ D, ∀ (k : Type) [Field k] (n : ℕ) (H A : Mat (Poly k n) 3),
      (∀ i j, (H i j).totalDegree≤1) → (∀ i j, (A i j).totalDegree≤1) →
      (determinantLevelFourMask H A).totalDegree≤D := by
  let I := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)
  let H₀ : Mat (MvPolynomial I ℤ) 3 := Matrix.of fun i j ↦ X (.inl (i,j))
  let A₀ : Mat (MvPolynomial I ℤ) 3 := Matrix.of fun i j ↦ X (.inr (i,j))
  let F := determinantLevelFourMask H₀ A₀
  refine ⟨F.totalDegree,?_⟩
  intro k _ n H A dh da
  let vals : I → Poly k n := Sum.elim (fun p ↦ H p.1 p.2) (fun p ↦ A p.1 p.2)
  let σ := (C : k →+* Poly k n).comp (Int.castRingHom k)
  let φ : MvPolynomial I ℤ →+* Poly k n := eval₂Hom σ vals
  have hm : H₀.map φ=H := Matrix.ext fun i j ↦ MvPolynomial.eval₂Hom_X' σ vals (.inl (i,j))
  have am : A₀.map φ=A := Matrix.ext fun i j ↦ MvPolynomial.eval₂Hom_X' σ vals (.inr (i,j))
  have eq : φ F=determinantLevelFourMask H A := (determinantLevelFourMask_map φ H₀ A₀).trans (by rw [hm,am])
  rw [←eq]
  have bound := totalDegree_eval₂_C_comp_le F (Int.castRingHom k) (f:=vals) (D:=1)
    (fun i _ ↦ by cases i with | inl p => exact dh p.1 p.2 | inr p => exact da p.1 p.2)
  exact bound.trans (Nat.mul_one _).le

end DimensionGrowth
