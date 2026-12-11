/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecializationCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexRankCertificate
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.TwoOutputMoment
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! In adapted coordinates the arithmetic certificate for the count for a large ternary quadratic block
depends only on the original cubic. The same coordinate presentation
descends to each good residue field. -/

public noncomputable section
open MvPolynomial Matrix Module NumberField
open scoped Classical
namespace DimensionGrowth

private theorem ternary_columns_scale {k : Type} [Field k] {m : ℕ} (a : k) (B : Fin m → Poly k 3) :
    binaryMomentRows (LargeTernaryCoordinates.binaryPart (fun i ↦ C a * B i)) =
      a • binaryMomentRows (LargeTernaryCoordinates.binaryPart B) := by
  ext i j
  simp [binaryMomentRows,LargeTernaryCoordinates.binaryPart,coeff_C_mul]

open LargeTernaryCoordinates

private theorem ternaryBlock_of_reading {k : Type} [Field k] [NeZero (2:k)] {m : ℕ}
    (F : Poly k (m+3)) (sym : (gram F).IsSymm) (det : (gram F).det≠0)
    (bh : ∀ i,(outputs F i).IsHomogeneous 2) (ch : (residual F).IsHomogeneous 3)
    (rank : 2 ≤ (columns F).rank) (form : 2*F=equation (gram F) (outputs F) (residual F)) :
    ternaryBlock F m false := by
  let a := (2:k)⁻¹
  have na : a≠0 := inv_ne_zero (NeZero.ne (2:k))
  have matrix : (a • gram F).det≠0 := by
    rw [Matrix.det_smul,Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ na) det
  let B := fun i ↦ C a*outputs F i
  have hr : 2 ≤ (binaryMomentRows (binaryPart B)).rank := by
    rw [show B=_ from rfl,ternary_columns_scale,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero na)]
    exact rank
  have all := quadricZeroCentre_binaryColumn_rank (binaryPart B)
  rw [finrank_range_mulVecLin] at all
  let e := splitEndpointCoordinates k m 3
  refine ⟨a • gram F,B,C a*residual F,sym.smul _,matrix,fun i ↦ (bh i).C_mul _,ch.C_mul _,
    hr.trans all,by simp, e.toLinearMap,e.surjective,?_⟩
  intro z
  let x := front (n:=3) z
  let t := back (m:=m) z
  have arg : Fin.append x t=z := Fin.append_castAdd_natAdd
  have h := congrArg (eval (Fin.append x t)) form
  rw [map_mul,map_ofNat,equation_eval,quadricZeroCentreModel,arg] at h
  change eval z F=t 0*quad (a • gram F) x + (fun i ↦ eval t (B i)) ⬝ᵥ x + eval t (C a*residual F)
  have scale : quad (a • gram F) x = a*quad (gram F) x := by
    change x ⬝ᵥ (a • gram F) *ᵥ x=a*(x ⬝ᵥ gram F *ᵥ x)
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
  have bs : (fun i ↦ eval t (B i))=a • quadricZeroCentreOutputs (outputs F) t := by
    ext i
    simp [B,quadricZeroCentreOutputs]
  rw [scale,bs,smul_dotProduct,smul_eq_mul,map_mul,eval_C]
  change 2*eval z F=t 0*quad (gram F) x+quadricZeroCentreOutputs (outputs F) t ⬝ᵥ x+eval t (residual F) at h
  apply (mul_left_cancel₀ (NeZero.ne (2:k)))
  rw [h]
  dsimp only [a]
  field_simp

/-- In fixed adapted coordinates, a number-field presentation with
unrestricted matrix, output and cubic heights specializes over the
residue field outside an ideal of norm bounded by the original cubic's
coefficient width. The exponent depends only on the number field and
the block dimension. -/
theorem largeTernary_adaptedReductionCertificate (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) (m+3)) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d:K) T) →
      ∀ (M : Mat K m) (B : Fin m → Poly K 3) (c : Poly K 3), M.IsSymm → M.det≠0 →
      (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
      2 ≤ finrank K (Submodule.span K (Set.range (quadricZeroCentreRestriction B))) →
      (∀ x t, eval (Fin.append x t) (map (algebraMap (𝓞 K) K) F)=
        quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
      ∃ w : 𝓞 K,w≠0 ∧ ((Ideal.span {w}).absNorm:ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] [NeZero (2:k)] (ρ : 𝓞 K →+* k),ρ w≠0 → ternaryBlock (map ρ F) m false := by
  let E := AffineTerms (m+3) 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun j : E ↦ (X (e j) : Poly ℤ p))
  obtain ⟨S,ranks⟩ := matrix_reductionTests (columns P)
  let H := insert (gram P).det S
  obtain ⟨D,cert⟩ := tests_normProduct K H
  refine ⟨D,?_⟩
  intro F T big hom width M B c sym det bh ch rank form
  let ι := algebraMap (𝓞 K) K
  let f := map ι F
  obtain ⟨gr,bs,cs,eq⟩ := recover f M sym B c form
  have binary : binaryPart B=quadricZeroCentreRestriction B := tailRestriction_eq B
  have col : columns f=(2:K) • binaryMomentRows (quadricZeroCentreRestriction B) := by
    change binaryMomentRows (binaryPart (outputs f))=_
    rw [show outputs f=(fun i ↦ C (2:K)*B i) from funext (fun i ↦ by simpa only [map_ofNat] using bs i),ternary_columns_scale,binary]
  have rk : 2 ≤ (columns f).rank := by
    rw [col,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2:K)≠0))]
    exact binaryMomentRows_rank _ (fun i ↦ homogeneous_linearPullback _ (bh i)) rank
  have nz : (gram f).det≠0 := by rw [gr,Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) det
  have gramSymm : (gram F).IsSymm := by
    apply Matrix.ext
    intro i j
    apply RingOfIntegers.coe_injective (K:=K)
    have sg : ((gram F).map ι).IsSymm := by rw [gram_map,show map ι F=f from rfl,gr]; exact sym.smul _
    exact sg.apply i j
  have outHom (i) : (outputs F i).IsHomogeneous 2 := by
    apply IsHomogeneous.of_map (f:=ι) RingOfIntegers.coe_injective
    rw [outputs_map,show map ι F=f from rfl,bs]
    simpa only [map_ofNat] using (bh i).C_mul (2:K)
  have cubic : (residual F).IsHomogeneous 3 := by
    apply IsHomogeneous.of_map (f:=ι) RingOfIntegers.coe_injective
    rw [residual_map,show map ι F=f from rfl,cs]
    simpa only [map_ofNat] using ch.C_mul (2:K)
  have identity : 2*F=equation (gram F) (outputs F) (residual F) := by
    apply map_injective ι RingOfIntegers.coe_injective
    simpa only [map_mul,map_ofNat,equation_map,gram_map,outputs_map,residual_map] using eq
  let t : Vec (𝓞 K) p := fun i ↦ F.coeff (e.symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have poly : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F hom.totalDegree_le
  have model {k : Type} [Field k] (ρ : 𝓞 K →+* k) : map (ρ.comp θ) P=map ρ F := by rw [←MvPolynomial.map_map,poly]
  obtain ⟨w,nw,bnd,keep⟩ := cert T t big (fun i ↦ width _)
  refine ⟨w,nw,bnd,?_⟩
  intro k _ _ ρ retained
  have live (s) (mem : s∈H) (h : (ι.comp θ) s≠0) : (ρ.comp θ) s≠0 := by
    intro van
    exact h ((congrArg ι ((keep (RingHom.ker ρ) retained s mem).mp van)).trans ι.map_zero)
  have goodGram (k' : Type) [Field k'] (φ : 𝓞 K →+* k') :
      (φ.comp θ) (gram P).det=(gram (map φ F)).det := by
    rw [RingHom.map_det]; change ((gram P).map (φ.comp θ)).det=_; rw [gram_map,model]
  have retainedDet := live _ (Finset.mem_insert_self ..) ((goodGram K ι).trans_ne nz)
  have preserved := ranks K k (ι.comp θ) (ρ.comp θ) (fun s hs ↦ live s (Finset.mem_insert_of_mem hs))
  rw [columns_map,columns_map,model,model] at preserved
  refine ternaryBlock_of_reading (map ρ F) (gram_map ρ F ▸ gramSymm.map ρ)
    ((goodGram k ρ).symm.trans_ne retainedDet) (fun i ↦ outputs_map ρ F i ▸ (outHom i).map ρ)
    (residual_map ρ F ▸ cubic.map ρ) (rk.trans preserved) ?_
  simpa only [map_mul,map_ofNat,equation_map,gram_map,outputs_map,residual_map] using congrArg (map ρ) identity

end DimensionGrowth
