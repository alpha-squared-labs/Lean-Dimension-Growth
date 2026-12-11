/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetTopStratum
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport

/-! Geometry of simultaneous zero products. A matrix annihilating T on
both sides is exactly a linear map from the cokernel of T to its kernel. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def matrixTwoSidedAnnihilator (T : Mat k n) : Submodule k (Mat k n) where
  carrier := {A | A*T=0 ∧ T*A=0}
  zero_mem' := by simp
  add_mem' := by rintro A B ⟨a,b⟩ ⟨c,d⟩; exact ⟨by rw [add_mul,a,c,add_zero],by rw [mul_add,b,d,add_zero]⟩
  smul_mem' := by rintro s A ⟨a,b⟩; exact ⟨by rw [Matrix.smul_mul,a,smul_zero],by rw [Matrix.mul_smul,b,smul_zero]⟩

theorem mem_matrixTwoSidedAnnihilator (A T : Mat k n) :
    A∈matrixTwoSidedAnnihilator T ↔ A*T=0 ∧ T*A=0 := Iff.rfl

theorem matrixTwoSidedAnnihilator_finrank (T : Mat k n) :
    finrank k (matrixTwoSidedAnnihilator T)=(n-T.rank)^2 := by
  let V := Vec k n
  let f := T.mulVecLin
  let L : ((V ⧸ f.range) →ₗ[k] f.ker) →ₗ[k] (V →ₗ[k] V) := {
    toFun := fun g ↦ (f.ker.subtype.comp g).comp f.range.mkQ
    map_add' := by intro g h; ext x; rfl
    map_smul' := by intro s g; ext x; rfl }
  let J : ((V ⧸ f.range) →ₗ[k] f.ker) →ₗ[k] Mat k n := LinearMap.toMatrix'.toLinearMap.comp L
  have linearize (g) : (J g).mulVecLin=L g := LinearMap.mulVecLin_toMatrix' _
  have faithful : Function.Injective J := by
    intro g h eq
    have same : L g=L h := by rw [←linearize,←linearize,eq]
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    obtain ⟨x,rfl⟩ := f.range.mkQ_surjective y
    exact DFunLike.congr_fun same x
  have image : J.range=matrixTwoSidedAnnihilator T := by
    ext A
    constructor
    · rintro ⟨g,rfl⟩
      constructor
      · apply Matrix.toLin'.injective
        change (J g*T).mulVecLin=(0 : Mat k n).mulVecLin
        rw [mulVecLin_mul,mulVecLin_zero,linearize]
        apply LinearMap.ext
        intro x
        change (g (f.range.mkQ (f x))).val=0
        rw [show f.range.mkQ (f x)=0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩,map_zero]
        rfl
      · apply Matrix.toLin'.injective
        change (T*J g).mulVecLin=(0 : Mat k n).mulVecLin
        rw [mulVecLin_mul,mulVecLin_zero,linearize]
        exact LinearMap.ext fun x ↦ (g (f.range.mkQ x)).property
    · rintro ⟨left,right⟩
      have mapZero {A B : Mat k n} (zero : A*B=0) : A.mulVecLin.comp B.mulVecLin=0 := by
        rw [←mulVecLin_mul,zero,mulVecLin_zero]
      let g := A.mulVecLin.codRestrict f.ker (fun x ↦ DFunLike.congr_fun (mapZero right) x)
      have kills : f.range≤g.ker := by
        rintro _ ⟨x,rfl⟩
        change g (f x)=0
        exact Subtype.ext (DFunLike.congr_fun (mapZero left) x)
      refine ⟨f.range.liftQ g kills,?_⟩
      apply Matrix.toLin'.injective
      change (J _).mulVecLin=A.mulVecLin
      rw [linearize]
      exact LinearMap.ext fun _ ↦ rfl
  have dim := LinearMap.finrank_range_of_inj faithful
  rw [image,Module.finrank_linearMap] at dim
  have kernelRank := f.finrank_range_add_finrank_ker
  have quotientRank := f.range.finrank_quotient_add_finrank
  have rank : finrank k f.range=T.rank := T.finrank_range_mulVecLin
  have vdim : finrank k V=n := finrank_fin_fun k
  change finrank k f.range+finrank k f.ker=finrank k V at kernelRank
  change finrank k (V ⧸ f.range)+finrank k f.range=finrank k V at quotientRank
  have a : finrank k f.ker=n-T.rank := by omega
  have b : finrank k (V ⧸ f.range)=n-T.rank := by omega
  simpa only [a,b,pow_two] using dim

/-- In the original geometric coordinates the whole dense-six
incidence with nonzero displacement fits in one four-dimensional
linear space, for any dual projection killing the normal. -/
theorem determinantCoset_denseSixSubspace (U : Vec k 8 →ₗ[k] Mat k 3) (inj : Function.Injective U)
    (L : Mat k 3 →ₗ[k] Vec k 8) (N : Mat k 3) (rank : 2≤N.rank) (kill : L N=0) :
    ∃ P : Submodule k (Vec k (8+8)), finrank k P≤4 ∧
      ∀ (h : Vec k 8) (A : Mat k 3), h≠0 → N*U h=0 → U h*N=0 →
        A*U h=0 → U h*A=0 → Fin.append h (L A)∈P := by
  let W := (matrixTwoSidedAnnihilator N).comap U
  have small : finrank k W≤1 := calc
    _ = finrank k (W.map U) := (Submodule.equivMapOfInjective U inj W).finrank_eq
    _ ≤ finrank k (matrixTwoSidedAnnihilator N) := Submodule.finrank_mono (Submodule.map_comap_le ..)
    _ ≤ 1 := by rw [matrixTwoSidedAnnihilator_finrank]; exact Nat.pow_le_pow_left (by omega : 3-N.rank≤1) 2
  by_cases bot : W=⊥
  · refine ⟨⊥,by simp,fun h A nonzero left right _ _ ↦ ?_⟩
    exact (nonzero (show h∈(⊥ : Submodule k (Vec k 8)) from bot ▸ (show h∈W from ⟨right,left⟩))).elim
  obtain ⟨u,wu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have span : k ∙ u=W := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr wu)
    (by rw [finrank_span_singleton nu]; exact small)
  let M := U u
  have nm : M≠0 := fun eq ↦ nu (inj (eq.trans U.map_zero.symm))
  have positive : 1≤M.rank := by
    by_contra! low
    have zero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show finrank k M.mulVecLin.range=0 by rw [finrank_range_mulVecLin]; omega))
    exact nm (by simpa using congrArg LinearMap.toMatrix' zero)
  let K := matrixTwoSidedAnnihilator M
  have dk : finrank k K≤4 := (matrixTwoSidedAnnihilator_finrank M).le.trans
    (Nat.pow_le_pow_left (by omega : 3-M.rank≤2) 2)
  let R := L.comp K.subtype
  have nN : N≠0 := by rintro rfl; rw [rank_zero] at rank; omega
  have inside : N∈K := ⟨wu.2,wu.1⟩
  have pos : 0<finrank k R.ker := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=R.ker)).mpr
    ⟨⟨⟨N,inside⟩,kill⟩,fun eq ↦ nN (congrArg (fun z : R.ker ↦ z.val.val) eq)⟩
  have dim := R.finrank_range_add_finrank_ker
  let J := (splitEndpointCoordinates k 8 8).symm
  let P := (W.prod R.range).map J.toLinearMap
  have product : finrank k P=finrank k W+finrank k R.range :=
    (J.finrank_map_eq _).trans ((W.prodEquiv R.range).finrank_eq.trans (Module.finrank_prod ..))
  refine ⟨P,by omega,fun h A nonzero left right aa bb ↦ ?_⟩
  have wh : h∈W := ⟨right,left⟩
  obtain ⟨c,rep⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ wh)
  have nc : c≠0 := fun zero ↦ nonzero (by rw [←rep,zero,zero_smul])
  have source : U h=c • M := by rw [←rep,map_smul]
  rw [source,Matrix.mul_smul] at aa
  rw [source,Matrix.smul_mul] at bb
  have inK : A∈K := ⟨(smul_eq_zero.mp aa).resolve_left nc,(smul_eq_zero.mp bb).resolve_left nc⟩
  exact ⟨(h,L A),⟨wh,⟨⟨A,inK⟩,rfl⟩⟩,rfl⟩

end DimensionGrowth
