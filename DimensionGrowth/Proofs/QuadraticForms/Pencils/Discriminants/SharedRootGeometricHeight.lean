/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootGlobalHeight

/-! A finite model for the common-root flag and its height normalized
over the fixed ground field. The two output rows can be geometric. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

theorem sharedRootTensorFlag_finiteModel {K : Type} [Field K] {n : ℕ} (F : Poly K n)
    (E S T H : Submodule (Alg K) (Vec (Alg K) n)) (flag : sharedRootTensorFlag (geometric F) E S T H) :
    ∃ L : IntermediateField K (Alg K), FiniteDimensional K L ∧ Normal K L ∧
      planeFieldExtension (Alg K) (planeFieldPoints L E)=E ∧
      planeFieldExtension (Alg K) (planeFieldPoints L S)=S ∧
      planeFieldExtension (Alg K) (planeFieldPoints L T)=T ∧
      planeFieldExtension (Alg K) (planeFieldPoints L H)=H ∧
      sharedRootTensorFlag (MvPolynomial.map (algebraMap K L) F) (planeFieldPoints L E)
        (planeFieldPoints L S) (planeFieldPoints L T) (planeFieldPoints L H) := by
  obtain ⟨es,sh,th,dim,f,u,onto,out,kf,kt,ku,values⟩ := flag
  obtain ⟨B,v,extB,bax⟩ := quotientMap_frameData f onto
  obtain ⟨D,w,extD,dax⟩ := quotientMap_frameData u out
  let data : (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) ⊕ (Fin 2 × Fin n) → Alg K :=
    Sum.elim (fun p ↦ B p.1 p.2) (Sum.elim (fun p ↦ v p.1 p.2) (Sum.elim (fun p ↦ D p.1 p.2)
      (fun p ↦ w p.1 p.2)))
  obtain ⟨L,fd,normal,member,planes⟩ := commonField_geometricPlanes K (fun i : Fin 4 ↦ ![E,S,T,H] i) data
  obtain ⟨f₀,pf,kf₀,ef⟩ := quotientMap_overField L f kf B v extB bax
    (fun i j ↦ member (.inl (i,j))) (fun i j ↦ member (.inr (.inl (i,j))))
  obtain ⟨u₀,pu,ku₀,eu⟩ := quotientMap_overField L u ku D w extD dax
    (fun i j ↦ member (.inr (.inr (.inl (i,j))))) (fun i j ↦ member (.inr (.inr (.inr (i,j)))))
  let φ := L.val.toRingHom
  let G := MvPolynomial.map (algebraMap K L) F
  have mapG : MvPolynomial.map φ G=geometric F := by
    rw [show G=_ from rfl,MvPolynomial.map_map]
    exact congrArg (fun ι : K →+* Alg K ↦ MvPolynomial.map ι F) (RingHom.ext L.val.commutes)
  have pair {m : ℕ} (M : Mat L m) (x y : Vec L m) :
      φ (x ⬝ᵥ M *ᵥ y) = extendVec φ x ⬝ᵥ M.map φ *ᵥ extendVec φ y := by
    rw [φ.map_dotProduct,show φ ∘ (M *ᵥ y)=M.map φ *ᵥ extendVec φ y from funext (φ.map_mulVec M y)]
    rfl
  have he : planeFieldExtension (Alg K) (planeFieldPoints L H)=H := planes 3
  have dh : finrank L (planeFieldPoints L H)=finrank (Alg K) H :=
    (planeFieldExtension_finrank (L:=Alg K) (planeFieldPoints L H)).symm.trans
      (congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ finrank (Alg K) P) he)
  refine ⟨L,fd,normal,planes 0,planes 1,planes 2,he,fun _ h ↦ es h,fun _ h ↦ sh h,fun _ h ↦ th h,
    dh ▸ dim,f₀,u₀,pf,pu,kf₀,?_,ku₀,?_⟩
  · intro x
    change f₀ x 1=0 ↔ extendVec φ x.val∈T
    rw [←kt ⟨extendVec φ x.val,x.property⟩,←ef x]
    exact (map_eq_zero_iff φ φ.injective).symm
  · intro s x y
    apply φ.injective
    rw [pair,pair,ef,ef]
    have tensor : (hessian G s.val).map φ=hessian (geometric F) (extendVec φ s.val) := by
      ext i j
      exact (hessianSamples_map φ G s.val i j).symm.trans (mapG ▸ rfl)
    have coeff : (binarySymmetricEntries (sharedRootMatrix *ᵥ u₀ s)).map φ =
        binarySymmetricEntries (sharedRootMatrix *ᵥ u ⟨extendVec φ s.val,s.property⟩) := by
      rw [←eu s]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sharedRootMatrix,binarySymmetricEntries,mulVec,dotProduct,Fin.sum_univ_two,extendVec,φ]
    rw [tensor,coeff]
    exact values ⟨extendVec φ s.val,s.property⟩ ⟨extendVec φ x.val,x.property⟩ ⟨extendVec φ y.val,y.property⟩

/-- The common-root height bound on four geometric spaces. The
constant can be chosen before the spaces and their defining field. -/
theorem sharedRootBinary_overClosure (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (E S T H : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → sharedRootTensorFlag (geometric F) E S T H →
      geometricPlaneHeight K E*geometricPlaneHeight K T^2 ≤ c*coeffHeight F^2*geometricPlaneHeight K H^3 := by
  obtain ⟨c,hc,field⟩ := sharedRootBinary_fieldHeight n
  refine ⟨c^finrank ℚ K,one_le_pow₀ hc,?_⟩
  intro F E S T H hom flag
  obtain ⟨L,fd,_,em,_,tm,hm,model⟩ := sharedRootTensorFlag_finiteModel F E S T H flag
  let _ : FiniteDimensional K L := fd
  let _ : NumberField L := NumberField.of_module_finite K L
  let d := finrank K L
  let J := geometricPlaneHeight (n:=n) K
  have nd : d≠0 := finrank_pos.ne'
  have height (P : Submodule (Alg K) (Vec (Alg K) n)) (m : planeFieldExtension (Alg K) (planeFieldPoints L P)=P) :
      (J P)^d=planeHeight (planeFieldPoints L P) := by
    rw [show J P=planeHeight (planeFieldPoints L P)^((d:ℝ)⁻¹) from geometricPlaneHeight_eq P L m]
    exact Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le nd
  change J E*(J T)^2 ≤ c^finrank ℚ K*coeffHeight F^2*(J H)^3
  have nonneg : 0 ≤ J H := by
    rw [show J H=_ from geometricPlaneHeight_eq H L hm]
    exact Real.rpow_nonneg (Height.mulHeight_pos _).le _
  apply le_of_pow_le_pow_left₀ nd (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hc) _)
    (sq_nonneg _)) (pow_nonneg nonneg _))
  have bound := field L _ _ _ _ _ (hom.map (algebraMap K L)) model
  rw [coefficientHeight_extension,←finrank_mul_finrank ℚ K L,pow_mul] at bound
  simpa only [mul_pow,pow_right_comm (J T) 2 d,pow_right_comm (J H) 3 d,pow_right_comm (coeffHeight F) 2 d,
    height E em,height T tm,height H hm] using bound

end DimensionGrowth
