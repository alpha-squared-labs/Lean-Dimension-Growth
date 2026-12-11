/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputHeight
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights

/-! Descent to a common finite field for all three binary outputs and
normalization of the original determinant inequality. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Keep the two quotient maps and their axis lifts over the same
finite normal field as the three planes. -/
theorem fullBinaryOutput_finiteModel {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (E S H : Submodule (Alg K) (Vec (Alg K) n)) (output : fullBinaryOutput (geometric F) E S H) :
    ∃ L : IntermediateField K (Alg K), FiniteDimensional K L ∧ Normal K L ∧
      planeFieldExtension (Alg K) (planeFieldPoints L E)=E ∧
      planeFieldExtension (Alg K) (planeFieldPoints L S)=S ∧
      planeFieldExtension (Alg K) (planeFieldPoints L H)=H ∧
      fullBinaryOutput (MvPolynomial.map (algebraMap K L) F) (planeFieldPoints L E)
        (planeFieldPoints L S) (planeFieldPoints L H) := by
  classical
  obtain ⟨es,sh,dim,f,u,surF,surU,kF,kU,values⟩ := output
  obtain ⟨B,v,bext,vax⟩ := quotientMap_frameData f surF
  obtain ⟨D,w,dext,wax⟩ := quotientMap_frameData u surU
  let data : (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 3 × Fin n) ⊕ (Fin 3 × Fin n) → Alg K :=
    Sum.elim (fun t ↦ B t.1 t.2) (Sum.elim (fun t ↦ v t.1 t.2) (Sum.elim (fun t ↦ D t.1 t.2) (fun t ↦ w t.1 t.2)))
  obtain ⟨L,fd,normal,member,planes⟩ := commonField_geometricPlanes K (fun i : Fin 3 ↦ ![E,S,H] i) data
  have he : planeFieldExtension (Alg K) (planeFieldPoints L H)=H := planes 2
  obtain ⟨f₀,pf,kf,ef⟩ := quotientMap_overField L f kF B v bext vax
    (fun i j ↦ member (.inl (i,j))) (fun i j ↦ member (.inr (.inl (i,j))))
  obtain ⟨u₀,pu,ku,eu⟩ := quotientMap_overField L u kU D w dext wax
    (fun i j ↦ member (.inr (.inr (.inl (i,j))))) (fun i j ↦ member (.inr (.inr (.inr (i,j)))))
  let φ := L.val.toRingHom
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
  refine ⟨L,fd,normal,planes 0,planes 1,he,fun _ h ↦ es h,fun _ h ↦ sh h,dh ▸ dim,f₀,u₀,pf,pu,kf,ku,?_⟩
  intro s x y
  apply φ.injective
  rw [pair,pair,ef,ef]
  have tensor : (hessian G s.val).map φ=hessian (geometric F) (extendVec φ s.val) := by
    ext i j
    exact (hessianSamples_map φ G s.val i j).symm.trans (mapG ▸ rfl)
  have coeff : (binarySymmetricEntries (u₀ s)).map φ = binarySymmetricEntries (u ⟨extendVec φ s.val,s.property⟩) := by
    rw [← eu s]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [tensor,coeff]
  exact values ⟨extendVec φ s.val,s.property⟩ ⟨extendVec φ x.val,x.property⟩ ⟨extendVec φ y.val,y.property⟩

/-- The determinant inequality on the given geometric flag. All
heights are relative to the original number field K. -/
theorem fullBinaryOutput_overClosure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (E S H : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → fullBinaryOutput (geometric F) E S H →
      geometricPlaneHeight K E*(geometricPlaneHeight K S)^2 ≤ c*coeffHeight F^3*(geometricPlaneHeight K H)^3 := by
  obtain ⟨c,hc,field⟩ := fullBinaryOutput_fieldHeight n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  intro F E S H hom output
  obtain ⟨L,fd,_,em,sm,hm,model⟩ := fullBinaryOutput_finiteModel F E S H output
  let _ : FiniteDimensional K L := fd
  let _ : NumberField L := NumberField.of_module_finite K L
  let d := finrank K L
  let J := geometricPlaneHeight (n:=n) K
  have dim : d≠0 := finrank_pos.ne'
  have height (P : Submodule (Alg K) (Vec (Alg K) n)) (m : planeFieldExtension (Alg K) (planeFieldPoints L P)=P) :
      (J P)^d=planeHeight (planeFieldPoints L P) := by
    rw [show J P=planeHeight (planeFieldPoints L P)^((d:ℝ)⁻¹) from geometricPlaneHeight_eq P L m]
    exact Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le dim
  have posH : 0 ≤ J H := by
    rw [show J H=planeHeight (planeFieldPoints L H)^((d:ℝ)⁻¹) from geometricPlaneHeight_eq H L hm]
    exact Real.rpow_nonneg (Height.mulHeight_pos _).le _
  have posT : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  change J E*(J S)^2 ≤ c^finrank ℚ K*coeffHeight F^3*(J H)^3
  apply le_of_pow_le_pow_left₀ dim (mul_nonneg
    (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _) (pow_nonneg posT _)) (pow_nonneg posH _))
  have bound := field L _ _ _ _ (hom.map (algebraMap K L)) model
  rw [coefficientHeight_extension,← finrank_mul_finrank ℚ K L,pow_mul] at bound
  simpa only [mul_pow,pow_right_comm (J S) 2 d,pow_right_comm (J H) 3 d,pow_right_comm (coeffHeight F) 3 d,
    height E em,height S sm,height H hm] using bound

end DimensionGrowth
