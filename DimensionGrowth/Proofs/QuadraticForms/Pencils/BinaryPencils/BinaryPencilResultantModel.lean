/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultantGlobal

/-! A common finite model for a pair of binary outputs with nonzero
resultant, and its determinant estimate over the algebraic closure. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

theorem coprimeBinaryOutput_finiteModel {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (E S H : Submodule (Alg K) (Vec (Alg K) n)) (output : coprimeBinaryOutput (geometric F) E S H) :
    ∃ L : IntermediateField K (Alg K), FiniteDimensional K L ∧ Normal K L ∧
      planeFieldExtension (Alg K) (planeFieldPoints L E)=E ∧
      planeFieldExtension (Alg K) (planeFieldPoints L S)=S ∧
      planeFieldExtension (Alg K) (planeFieldPoints L H)=H ∧
      coprimeBinaryOutput (MvPolynomial.map (algebraMap K L) F) (planeFieldPoints L E)
        (planeFieldPoints L S) (planeFieldPoints L H) := by
  classical
  obtain ⟨es,sh,dim,f,u,Q,surF,surU,nq,kF,kU,values⟩ := output
  obtain ⟨B,v,bext,vax⟩ := quotientMap_frameData f surF
  obtain ⟨D,w,dext,wax⟩ := quotientMap_frameData u surU
  let data : (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 3 × Fin 2) → Alg K :=
    Sum.elim (fun t ↦ B t.1 t.2) (Sum.elim (fun t ↦ v t.1 t.2) (Sum.elim (fun t ↦ D t.1 t.2)
      (Sum.elim (fun t ↦ w t.1 t.2) (fun t ↦ Q t.1 t.2))))
  obtain ⟨L,fd,normal,member,planes⟩ := commonField_geometricPlanes K (fun i : Fin 3 ↦ ![E,S,H] i) data
  have he : planeFieldExtension (Alg K) (planeFieldPoints L H)=H := planes 2
  obtain ⟨f₀,pf,kf,ef⟩ := quotientMap_overField L f kF B v bext vax
    (fun i j ↦ member (.inl (i,j))) (fun i j ↦ member (.inr (.inl (i,j))))
  obtain ⟨u₀,pu,ku,eu⟩ := quotientMap_overField L u kU D w dext wax
    (fun i j ↦ member (.inr (.inr (.inl (i,j))))) (fun i j ↦ member (.inr (.inr (.inr (.inl (i,j))))))
  let φ := L.val.toRingHom
  let q : Matrix (Fin 3) (Fin 2) L := Matrix.of fun i j ↦ ⟨Q i j,member (.inr (.inr (.inr (.inr (i,j)))))⟩
  have qres : φ (binaryPencilResultant q)=binaryPencilResultant Q := by
    simp only [binaryPencilResultant,binaryOutputPairMinor_formula,map_sub,map_pow,map_mul,map_ofNat]
    rfl
  let G := MvPolynomial.map (algebraMap K L) F
  have mapG : MvPolynomial.map φ G=geometric F := by
    rw [show G=_ from rfl,MvPolynomial.map_map]
    exact congrArg (fun ι : K →+* Alg K ↦ MvPolynomial.map ι F) (RingHom.ext L.val.commutes)
  have pair {m : ℕ} (P : Mat L m) (x y : Vec L m) :
      φ (x ⬝ᵥ P *ᵥ y) = extendVec φ x ⬝ᵥ P.map φ *ᵥ extendVec φ y := by
    rw [φ.map_dotProduct,show φ ∘ (P *ᵥ y)=P.map φ *ᵥ extendVec φ y from funext (φ.map_mulVec P y)]
    rfl
  have dh : finrank L (planeFieldPoints L H)=finrank (Alg K) H :=
    (planeFieldExtension_finrank (L:=Alg K) (planeFieldPoints L H)).symm.trans
      (congrArg (fun U : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) U) he)
  refine ⟨L,fd,normal,planes 0,planes 1,he,fun _ h ↦ es h,fun _ h ↦ sh h,dh ▸ dim,f₀,u₀,q,pf,pu,
    fun eq ↦ nq (qres.symm.trans ((congrArg φ eq).trans φ.map_zero)),kf,ku,?_⟩
  intro s x y
  apply φ.injective
  rw [pair,pair,ef,ef]
  have tensor : (hessian G s.val).map φ=hessian (geometric F) (extendVec φ s.val) := by
    ext i j
    exact (hessianSamples_map φ G s.val i j).symm.trans (mapG ▸ rfl)
  have mapped : q.map φ=Q := by ext; rfl
  have uc : extendVec φ (q *ᵥ u₀ s)=Q *ᵥ u ⟨extendVec φ s.val,s.property⟩ := by
    rw [← eu s,← mapped]
    exact funext (φ.map_mulVec q (u₀ s))
  have coeff : (binarySymmetricEntries (q *ᵥ u₀ s)).map φ =
      binarySymmetricEntries (Q *ᵥ u ⟨extendVec φ s.val,s.property⟩) := by
    rw [← uc]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [tensor,coeff]
  exact values ⟨extendVec φ s.val,s.property⟩ ⟨extendVec φ x.val,x.property⟩ ⟨extendVec φ y.val,y.property⟩

/-- Ground-field-normalized determinant inequality on the supplied
geometric flag with two coprime binary outputs. -/
theorem coprimeBinaryOutput_overClosure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (E S H : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → coprimeBinaryOutput (geometric F) E S H →
      geometricPlaneHeight K E*geometricPlaneHeight K S ≤ c*coeffHeight F^2*(geometricPlaneHeight K H)^2 := by
  obtain ⟨c,hc,field⟩ := coprimeBinaryOutput_fieldHeight n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  intro F E S H hom output
  obtain ⟨L,fd,_,em,sm,hm,model⟩ := coprimeBinaryOutput_finiteModel F E S H output
  let _ : FiniteDimensional K L := fd
  let _ : NumberField L := NumberField.of_module_finite K L
  let d := finrank K L
  let J := geometricPlaneHeight (n:=n) K
  have dim : d≠0 := finrank_pos.ne'
  have height (P : Submodule (Alg K) (Vec (Alg K) n)) (m : planeFieldExtension (Alg K) (planeFieldPoints L P)=P) :
      (J P)^d=planeHeight (planeFieldPoints L P) := by
    rw [show J P=planeHeight (planeFieldPoints L P)^((d:ℝ)⁻¹) from geometricPlaneHeight_eq P L m]
    exact Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le dim
  change J E*J S ≤ c^finrank ℚ K*coeffHeight F^2*(J H)^2
  apply le_of_pow_le_pow_left₀ dim (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) (sq_nonneg _)) (sq_nonneg _))
  have bound := field L _ _ _ _ (hom.map (algebraMap K L)) model
  rw [coefficientHeight_extension,← finrank_mul_finrank ℚ K L,pow_mul] at bound
  simpa only [mul_pow,pow_right_comm (J H) 2 d,pow_right_comm (coeffHeight F) 2 d,
    height E em,height S sm,height H hm] using bound

end DimensionGrowth
