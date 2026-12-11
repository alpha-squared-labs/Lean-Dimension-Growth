/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorIncidence
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! Polynomial tests for the full radical and its common hyperplane. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.EndpointFactorFrame
variable {n s : ℕ}

def projected {R : Type} [CommRing R] (w : Vec R n) (i : Fin n) (x : Vec R n) : Vec R n :=
  x - (w ⬝ᵥ x) • Pi.single i 1

def polarValue {R : Type} [CommRing R] (F : Poly R n) (a x : Vec R n) :=
  a ⬝ᵥ fun j ↦ eval x (pderiv j F)

theorem polarValue_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (F : Poly R n) (a x : Vec R n) :
    φ (polarValue F a x) = polarValue (map φ F) (φ ∘ a) (φ ∘ x) := by
  simp [polarValue,dotProduct,map_eval,pderiv_map]

theorem projected_map {R L : Type} [CommRing R] [CommRing L] (φ : R →+* L)
    (w : Vec R n) (i : Fin n) (x : Vec R n) :
    φ ∘ projected w i x = projected (φ ∘ w) i (φ ∘ x) := by
  ext j
  simp [projected,dotProduct,Pi.single_apply,apply_ite φ]

theorem grid_iff {k : Type} [Field k] [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (a w : Vec k n) (i : Fin n) (pivot : w i = 1) :
    (∀ g : Fin n → Fin 3, polarValue F a (projected w i (fun j ↦ ((g j).val : k))) = 0) ↔
      ∀ x : Vec k n, w ⬝ᵥ x = 0 → eval x (polar F a) = 0 := by
  let L := LinearMap.id (R:=k) (M:=Vec k n) - (dotProductEquiv k (Fin n) w).smulRight (Pi.single i 1)
  have lp (x) : L x = projected w i x := rfl
  have val (x) : polarValue F a x = eval x (polar F a) := (eval_polar_eq_dot_gradient ..).symm
  constructor
  · intro grid
    let P := linearPullback L (polar F a)
    have zero : P = 0 := by
      by_contra nz
      obtain ⟨g,hg⟩ := boundedPolynomialValue P nz
        (homogeneous_linearPullback L (cubicPolar_homogeneous hom a)).totalDegree_le
      apply hg
      rw [show P = _ from rfl,eval_linearPullback,lp,←val]
      exact grid g
    intro x hx
    have fix : L x = x := by simp [lp,projected,hx]
    have test := congrArg (eval x) zero
    simpa only [P,eval_linearPullback,fix,map_zero] using test
  · intro van g
    rw [val]
    apply van
    simp [projected,dotProduct_sub,dotProduct_smul,pivot]

/-- A matrix in frame coordinates presents the whole radical when its
three columns are independent nullvectors and the transverse rank is at
least the complementary dimension. -/
theorem present {k : Type} [Field k] {M : Matrix (Fin n) (Fin s) k} {Q : Mat k n}
    {B : Matrix (Fin s) (Fin 3) k} (full : M.rank = s) (basis : B.rank = 3)
    (null : (Mᵀ * Q * M) * B = 0) (large : s ≤ (Mᵀ * Q * M).rank + 3) :
    (M*B).mulVecLin.range = restrictedMatrixRadical Q M.mulVecLin.range := by
  let S := M.mulVecLin.range
  let A := restrictedMatrixRadical Q S
  have inj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by
    have rank := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun,full] at rank; omega))
  have dim := flagFrame_gramRank M Q inj
  have dimA : finrank k A ≤ 3 := by dsimp only [A,S]; omega
  have sz : (M*B).rank = 3 := by
    rw [←finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.range_comp,
      ←(Submodule.equivMapOfInjective M.mulVecLin inj B.mulVecLin.range).finrank_eq,finrank_range_mulVecLin,basis]
  apply Submodule.eq_of_le_of_finrank_le _ (by rw [finrank_range_mulVecLin,sz];exact dimA)
  rintro _ ⟨x,rfl⟩
  have zero : (Mᵀ * Q * M) *ᵥ (B *ᵥ x) = 0 := by rw [mulVec_mulVec,null,zero_mulVec]
  have orth : coordinateAnnihilator S = Mᵀ.mulVecLin.ker := by
    rw [show S = _ from M.range_mulVecLin]
    exact coordinateAnnihilator_frame Mᵀ
  change (M * B) *ᵥ x ∈ S ⊓ (coordinateAnnihilator S).comap Q.mulVecLin
  rw [←mulVec_mulVec,Submodule.mem_inf,Submodule.mem_comap,orth,LinearMap.mem_ker]
  exact ⟨⟨_,rfl⟩,by simpa only [mulVecLin_apply,←mulVec_mulVec] using zero⟩

/-- A full radical presentation exists for every seven-dimensional
normal frame of transverse rank four. -/
theorem basis_of_rank {k : Type} [Field k] (M : Matrix (Fin n) (Fin s) k) (Q : Mat k n)
    (size : (Mᵀ * Q * M).rank + 3 = s) :
    ∃ B : Matrix (Fin s) (Fin 3) k, B.rank = 3 ∧ (Mᵀ * Q * M) * B = 0 := by
  let G := Mᵀ * Q * M
  let V := G.mulVecLin.ker
  have rank := G.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have dim : finrank k V = 3 := by change finrank k G.mulVecLin.ker = 3; change G.rank + 3 = s at size; omega
  let b := finBasisOfFinrankEq k V dim
  let P := frameEmbedding b
  let B := P.toMatrix'
  have lin : B.mulVecLin = P := LinearMap.mulVecLin_toMatrix' _
  have span : P.range = V := by simp [P,frameEmbedding,LinearMap.range_comp]
  refine ⟨B,by rw [←finrank_range_mulVecLin,lin,span,dim],?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul,lin,Matrix.mulVecLin_zero]
  exact LinearMap.ext fun x ↦ (span ▸ P.mem_range_self x : P x ∈ V)

end DimensionGrowth.EndpointFactorFrame
