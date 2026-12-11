/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionRankOne
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantIncidenceSpan

/-! To descend the determinant it suffices to determine the two
projective factor actions of a rank-one incidence isomorphism. Agreement
at the incidence points already gives equality on the full trace space. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

def determinantProjectiveIncidencePreservers (L : Type) [Field L] (r : ℕ) : Prop :=
  ∀ (n : ℕ) (A B : Vec L n →ₗ[L] Mat L 3) (N P : Mat L 3),
    N.rank=r → P.rank=r → Function.Injective A → Function.Injective B →
    Set.range A={M | (N*M).trace=0} → Set.range B={M | (P*M).trace=0} →
    (∀ x,(A x).rank≤1 ↔ (B x).rank≤1) →
    ∃ (twist : Bool) (U V : Mat L 3), IsUnit U ∧ IsUnit V ∧
      ∀ x,(B x).rank≤1 → ∃ c : L,A x=c • (U*(if twist then (B x)ᵀ else B x)*V)

theorem determinantField_projectiveExtension {k : Type} [Field k] {r : ℕ}
    (projective : determinantProjectiveIncidencePreservers k r) : determinantIncidencePreservers k r := by
  intro n A B N P hn hp ia ib ra rb rk
  obtain ⟨twist,U,V,hu,hv,on⟩ := projective n A B N P hn hp ia ib ra rb rk
  let σ : Mat k 3 ≃ₗ[k] Mat k 3 := if twist then transposeLinearEquiv (Fin 3) (Fin 3) k k else LinearEquiv.refl k _
  let J := (LinearMap.mulRight k V).comp ((LinearMap.mulLeft k U).comp σ.toLinearMap)
  have angle (M : Mat k 3) : J M=U*(if twist then Mᵀ else M)*V := by cases twist <;> rfl
  have faithful : Function.Injective J := fun _ _ eq ↦ σ.injective (hu.mul_right_inj.mp (hv.mul_left_inj.mp eq))
  obtain ⟨R,left⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ib)
  have inv (x : Vec k n) : R (B x)=x := DFunLike.congr_fun left x
  obtain ⟨c,all⟩ := determinantField_scalarOnIncidence P (A.comp R) J
    (fun _ _ zero ↦ faithful (zero.trans J.map_zero.symm)) (fun M low van ↦ by
      obtain ⟨x,rfl⟩ := (show M∈Set.range B from rb.symm ▸ van)
      simpa only [LinearMap.comp_apply,inv,angle] using on x low)
  have value (x : Vec k n) : A x=c • J (B x) := by
    have zero : (P*B x).trace=0 := (show B x∈{M | (P*M).trace=0} from rb ▸ Set.mem_range_self x)
    simpa only [LinearMap.comp_apply,inv] using all (B x) zero
  have nc : c≠0 := by
    intro zero
    let e : Vec k 3 := Pi.single 0 1
    obtain ⟨y,ny,van,_⟩ := determinantField_commonRow P e e
    obtain ⟨x,hx⟩ := (show vecMulVec e y∈Set.range B from rb.symm ▸ van)
    have ax : A x=0 := by rw [value,zero,zero_smul]
    have xz := ia (ax.trans A.map_zero.symm)
    have yz : vecMulVec e y=0 := hx.symm.trans ((congrArg B xz).trans B.map_zero)
    exact ny (funext fun i ↦ by simpa [vecMulVec,e] using congrFun (congrFun yz 0) i)
  have unit : IsUnit (c • U) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_smul]
    exact ((isUnit_iff_ne_zero.mpr nc).pow _).mul ((Matrix.isUnit_iff_isUnit_det U).mp hu))
  exact ⟨twist,c • U,V,unit,hv,fun x ↦ by rw [value,angle,Matrix.smul_mul,Matrix.smul_mul]⟩

theorem formsOfDeterminant_of_projectiveFactors
    (classify : ∀ (k : Type) [Field k] [Fintype k],3<ringChar k →
      ∀ r : ℕ,r=0 ∨ r=2 ∨ r=3 → determinantProjectiveIncidencePreservers (Alg k) r) : Claim.formsOfDeterminant :=
  formsOfDeterminant_of_incidencePreservers fun k _ _ large r allowed ↦
    determinantField_projectiveExtension (classify k large r allowed)

end DimensionGrowth
