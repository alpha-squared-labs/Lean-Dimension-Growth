/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreSpecialization
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.TernaryCentreCongruence
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates

/-! Rational coordinates for a rank-two projection centre. Diagonal
reduction uses only an orthogonal basis over the original field. The
nonzero coefficient of the binary pencil retains its square class. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def ternaryRankTwoValue (κ : k) (x : Vec k 3) : Vec k 5 :=
  ![x 0^2+κ*x 1^2,x 0*x 1,x 0*x 2,x 1*x 2,x 2^2]

private theorem diagonalCentre (two : (2:k)≠0) (A : Mat k 3) (sym : A.IsSymm) (rank : A.rank=2) :
    ∃ (V : Mat k 3) (a b : k),IsUnit V ∧ a≠0 ∧ b≠0 ∧ V*A*Vᵀ=diagonal ![a,b,0] := by
  let := invertibleOfNonzero two
  have symB : LinearMap.IsSymm A.toBilin' := ⟨fun x y ↦ by
    simp only [Matrix.toBilin'_apply',RingHom.id_apply]; exact sym.dotProduct_mulVec_comm⟩
  obtain ⟨b,orth⟩ : ∃ b : Basis (Fin 3) k (Vec k 3), A.toBilin'.IsOrthoᵢ b := by
    have ex := LinearMap.BilinForm.exists_orthogonal_basis symB
    rwa [show finrank k (Vec k 3)=3 from finrank_fin_fun k] at ex
  obtain ⟨U,unit,diag⟩ := orthogonalCentreFrame A b orth
  let w (i : Fin 3) := A.toBilin' (b i) (b i)
  have card : (Finset.univ.filter (fun i ↦ w i≠0)).card=A.rank := by
    have det := (isUnit_iff_isUnit_det _).mp unit
    rw [←Fintype.card_subtype,←Matrix.rank_diagonal,←show U*A*Uᵀ=diagonal w from diag,
      rank_mul_eq_left_of_isUnit_det _ _ (by rwa [det_transpose]),rank_mul_eq_right_of_isUnit_det _ _ det]
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp (show 1<(Finset.univ.filter (fun i ↦ w i≠0)).card by omega)
  obtain ⟨σ,si,sj⟩ := reorderTwo i j ij
  let b' := b.reindex σ.symm
  have reindex (h : Fin 3) : b' h=b (σ h) := by simp [b']
  obtain ⟨V,uv,form⟩ := orthogonalCentreFrame A b' (by
    intro i j ne
    change A.toBilin' (b' i) (b' j)=0
    rw [reindex,reindex]
    exact orth (i:=σ i) (j:=σ j) (σ.injective.ne ne))
  let d (h : Fin 3) := w (σ h)
  have diagonalized : V*A*Vᵀ=diagonal d := by simpa only [reindex] using form
  have d0 : d 0≠0 := by simpa only [d,si] using (Finset.mem_filter.mp hi).2
  have d1 : d 1≠0 := by simpa only [d,sj] using (Finset.mem_filter.mp hj).2
  have sing : A.det=0 := by
    by_contra nz
    have full := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
    simp [rank] at full
  have val := congrArg Matrix.det diagonalized
  rw [det_mul,det_mul,sing,mul_zero,zero_mul,det_diagonal,Fin.prod_univ_three] at val
  have d2 : d 2=0 := (mul_eq_zero.mp val.symm).resolve_left (mul_ne_zero d0 d1)
  refine ⟨V,d 0,d 1,uv,d0,d1,diagonalized.trans (congrArg diagonal (funext fun i ↦ ?_))⟩
  fin_cases i <;> first | rfl | exact d2

private def diagonalRead (κ : k) : Mat k 3 →ₗ[k] Vec k 5 where
  toFun A := ![A 0 0+κ*A 1 1,A 0 1,A 0 2,A 1 2,A 2 2]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' s x := by ext i; fin_cases i <;> simp; ring

private theorem diagonalRead_surjective (V : Mat k 3) (unit : IsUnit V) (κ : k) :
    Function.Surjective ((diagonalRead κ).comp (centreCongruence V)) := by
  intro y
  let B : Mat k 3 := !![y 0,y 1,y 2;y 1,0,y 3;y 2,y 3,y 4]
  have sym : Bᵀ=B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let A := V⁻¹*B*(V⁻¹)ᵀ
  have symA : Aᵀ=A := by simp only [A,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  let c := ![A 0 0,A 0 1,A 0 2,A 1 1,A 1 2,A 2 2]
  have mat : sixTernarySymmetric c=A := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact congrFun (congrFun symA _) _
  have inv := Matrix.mul_nonsing_inv V ((isUnit_iff_isUnit_det _).mp unit)
  have right : (V⁻¹)ᵀ*Vᵀ=1 := by rw [←transpose_mul,inv,transpose_one]
  have restore : V*A*Vᵀ=B := calc
    _ = (V*V⁻¹)*B*((V⁻¹)ᵀ*Vᵀ) := by dsimp only [A]; simp only [Matrix.mul_assoc]
    _ = B := by rw [inv,right,one_mul,mul_one]
  refine ⟨c,?_⟩
  change diagonalRead κ (V*sixTernarySymmetric c*Vᵀ)=y
  rw [mat,restore]
  ext i; fin_cases i <;> simp [diagonalRead,B]

/-- All five independent ternary quadrics from a rank-two centre have
the displayed rational diagonal-pencil frame. A nonsplit double cover
of the binary output line is retained by the parameter κ. -/
theorem fiveTernary_rankTwo_coordinates (H : NormalForms k 3 5) (two : (2:k)≠0) (rank : ternaryProjectionRank 2 H) :
    ∃ (κ : k) (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5),κ≠0 ∧
      ∀ x,T (H.mapValue x)=ternaryRankTwoValue κ (S x) := by
  obtain ⟨L,c,onto,ker,values,rank⟩ := rank
  obtain ⟨V,a,b,unit,na,nb,normal⟩ := diagonalCentre two (sixTernarySymmetric c) (symmetricEntries_symm c) rank
  let κ := -a/b
  let S := LinearEquiv.ofBijective V.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  let J := (diagonalRead κ).comp (centreCongruence V)
  have vanish : J c=0 := by
    change diagonalRead κ (V*sixTernarySymmetric c*Vᵀ)=0
    rw [normal]
    ext i; fin_cases i <;> simp [diagonalRead,κ,nb]
  have sub : L.ker≤J.ker := by rwa [ker,Submodule.span_singleton_le_iff_mem]
  let U := L.liftOfSurjective onto ⟨J,sub⟩
  have desc (z : Vec k 6) : U (L z)=J z := LinearMap.equivOfSurjective_apply onto sub
  have surj : Function.Surjective U := by
    intro y
    obtain ⟨b,eq⟩ := diagonalRead_surjective V unit κ y
    exact ⟨L b,(desc b).trans eq⟩
  let T := LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr surj,surj⟩
  refine ⟨κ,S,T,div_ne_zero (neg_ne_zero.mpr na) nb,fun x ↦ ?_⟩
  change U (H.mapValue x)=_
  rw [←values,desc]
  change diagonalRead κ (V*sixTernarySymmetric (sixTernarySquare x)*Vᵀ)=ternaryRankTwoValue κ (V *ᵥ x)
  rw [sixTernarySymmetric_square,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  ext i; fin_cases i <;> simp [diagonalRead,ternaryRankTwoValue,vecMulVec,pow_two]

end DimensionGrowth
