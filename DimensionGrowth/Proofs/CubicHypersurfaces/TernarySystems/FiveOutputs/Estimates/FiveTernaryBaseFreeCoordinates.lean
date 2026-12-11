/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.TernaryCentreCongruence
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryNonsquareStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import Mathlib.LinearAlgebra.Isomorphisms

/-! Original bases for arbitrary base-point-free projections of the
ternary Veronese surface and their actual two-endpoint support. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem symmetricEntries_symm (c : Vec k 6) : (sixTernarySymmetric c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem baseFreeCentre_rank [IsAlgClosed k] (M : NormalForms k 3 5) (free : M.base=∅)
    (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6) (nc : c≠0) (ker : L.ker=k ∙ c)
    (values : ∀ x, L (sixTernarySquare x)=M.mapValue x) : 2≤(sixTernarySymmetric c).rank := by
  by_contra! low
  obtain ⟨j,u,v,uj,eq⟩ := determinantRankOne_normalized (sixTernarySymmetric c) (by omega)
  have sym := symmetricEntries_symm c
  have row (i : Fin 3) : v i=v j*u i := by
    simpa only [eq,vecMulVec_apply,uj,one_mul,mul_comm (u i)] using sym.apply i j
  have eqc : c=v j • sixTernarySquare u := by
    apply sixTernarySymmetric_injective
    rw [map_smul,sixTernarySymmetric_square,eq]
    ext i l
    change u i*v l=v j*(u i*u l)
    rw [row l]; ring
  have ne : v j≠0 := fun z ↦ nc (by simpa only [z,zero_smul] using eqc)
  have zero : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  rw [eqc,map_smul,values] at zero
  have van := (smul_eq_zero.mp zero).resolve_left ne
  have u0 : u=0 := (M.baseFree_zeroFibre free ▸ (show u∈M.fiber 0 from van) : u∈({0}:Set (Vec k 3)))
  exact zero_ne_one ((congrFun u0 j).symm.trans uj)

private def centreCongruence (P : Mat k 3) : Vec k 6 →ₗ[k] Mat k 3 where
  toFun c := P*sixTernarySymmetric c*Pᵀ
  map_add' x y := by simp only [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' s x := by simp

private def centreRead (κ : k) : Mat k 3 →ₗ[k] Vec k 5 where
  toFun A := ![A 0 0,A 1 1,A 0 2,A 1 2,A 2 2-κ*A 0 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' s x := by
    ext i; fin_cases i <;> simp <;> ring

private theorem centreRead_surjective (P : Mat k 3) (unit : IsUnit P) (κ : k) :
    Function.Surjective ((centreRead κ).comp (centreCongruence P)) := by
  intro y
  let B : Mat k 3 := !![y 0,0,y 2;0,y 1,y 3;y 2,y 3,y 4]
  have sym : Bᵀ=B := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  let A := P⁻¹*B*(P⁻¹)ᵀ
  have symA : Aᵀ=A := by simp only [A,transpose_mul,transpose_transpose,sym,Matrix.mul_assoc]
  let c := ![A 0 0,A 0 1,A 0 2,A 1 1,A 1 2,A 2 2]
  have mat : sixTernarySymmetric c=A := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact congrFun (congrFun symA _) _
  have inv := Matrix.mul_nonsing_inv P ((isUnit_iff_isUnit_det _).mp unit)
  have right : (P⁻¹)ᵀ*Pᵀ=1 := by rw [←transpose_mul,inv,transpose_one]
  have restore : P*A*Pᵀ=B := calc
    _ = (P*P⁻¹)*B*((P⁻¹)ᵀ*Pᵀ) := by dsimp only [A]; simp only [Matrix.mul_assoc]
    _ = B := by rw [inv,right,one_mul,mul_one]
  refine ⟨c,?_⟩
  change centreRead κ (P*sixTernarySymmetric c*Pᵀ)=y
  rw [mat,restore]
  ext i; fin_cases i <;> simp [B,centreRead]

/-- A rank-two or rank-three centre gives the same five quadratic
coordinate expressions up to invertible linear transformations of
the original source and output. -/
theorem fiveTernary_coordinates_of_centreRank [IsAlgClosed k] (M : NormalForms k 3 5)
  (two : (2:k)≠0)
    (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6) (onto : Function.Surjective L) (ker : L.ker=k ∙ c)
    (values : ∀ x, L (sixTernarySquare x)=M.mapValue x) (rank : 2≤(sixTernarySymmetric c).rank) :
    ∃ (κ : k) (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5),
      (κ≠0 ↔ (sixTernarySymmetric c).rank=3) ∧ ∀ x, T (M.mapValue x)=ternaryNonsquareCentreMap κ
        (S x) := by
  obtain ⟨P,a,κ,unit,na,normal⟩ := ternaryCentre_normalMatrix two (sixTernarySymmetric c)
    (symmetricEntries_symm c) rank
  let S := LinearEquiv.ofBijective P.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  let J := (centreRead κ).comp (centreCongruence P)
  have vanish : J c=0 := by
    change centreRead κ (P*sixTernarySymmetric c*Pᵀ)=0
    rw [normal,map_smul]
    have zero : centreRead κ (ternaryCentreMatrix κ)=0 := by
      ext i; fin_cases i <;> simp [centreRead,ternaryCentreMatrix]
    rw [zero,smul_zero]
  have sub : L.ker≤J.ker := by rwa [ker,Submodule.span_singleton_le_iff_mem]
  let U := L.liftOfSurjective onto ⟨J,sub⟩
  have desc (b : Vec k 6) : U (L b)=J b := LinearMap.equivOfSurjective_apply onto sub
  have surj : Function.Surjective U := by
    intro y
    obtain ⟨b,eq⟩ := centreRead_surjective P unit κ y
    exact ⟨L b,(desc b).trans eq⟩
  let T := LinearEquiv.ofBijective U ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    rfl).mpr surj,surj⟩
  refine ⟨κ,S,T,ternaryCentre_fullRank_iff _ P a κ unit na normal,fun x ↦ ?_⟩
  change U (M.mapValue x)=_
  rw [←values,desc]
  change centreRead κ (P*sixTernarySymmetric (sixTernarySquare x)*Pᵀ)=ternaryNonsquareCentreMap κ
    (P *ᵥ x)
  rw [sixTernarySymmetric_square,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  ext i; fin_cases i <;> simp [centreRead,ternaryNonsquareCentreMap,vecMulVec,pow_two] <;> ring

/-- For any base-point-free independent system of five ternary quadrics
over an algebraically closed field of characteristic different from two,
the high two-endpoint locus has codimension at least four. -/
theorem fiveTernary_baseFree_codimension [IsAlgClosed k] (M : NormalForms k 3 5) (two : (2:k)≠0)
    (free : M.base=∅) :
    codimAtLeast {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} 4 := by
  obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre M
  obtain ⟨κ,S,T,_,model⟩ := fiveTernary_coordinates_of_centreRank M two L c onto ker values
    (baseFreeCentre_rank M free L c nc ker values)
  exact fiveTernary_nonsquareCentre_codimension M κ two S T model

end DimensionGrowth
