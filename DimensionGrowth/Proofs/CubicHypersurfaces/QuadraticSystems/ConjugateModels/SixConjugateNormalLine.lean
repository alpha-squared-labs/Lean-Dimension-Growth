/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseConjugateDirections
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftFibres
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Algebra.MvPolynomial.Funext

/-! Six independent quaternary quadrics force all Galois conjugate
free planes to have their normal projections on one fixed line. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- Variation in s output dimensions along an r-dimensional family of
translations leaves at most s linear tests and all degree-two monomials
in the complementary 4-r variables. -/
theorem quaternaryOutputs_variationDimension {k : Type} [Field k] [Infinite k] {f : ℕ} (M : NormalForms k 4 f)
    (Z : Submodule k (Vec k 4)) (J : Submodule k (Vec k f))
    (variation : ∀ z∈Z,∀ x,M.mapValue (x+z)-M.mapValue x∈J) :
    f≤finrank k J+(4-finrank k Z).multichoose 2 := by
  obtain ⟨Y,compl⟩ := Z.exists_isCompl
  let split := Z.prodEquivOfIsCompl Y compl
  have cod : finrank k Y=4-finrank k Z := by
    have d := split.finrank_eq
    rw [finrank_prod,finrank_fin_fun] at d;omega
  let coords := (finBasis k Y).equivFun
  let L := Y.subtype.comp coords.symm.toLinearMap
  let W := homogeneousSubmodule (Fin (finrank k Y)) k 2
  let test (i : Fin f) : W := ⟨linearPullback L (M.outputs i),homogeneous_linearPullback L (M.quadratic i)⟩
  let restrict := Fintype.linearCombination k test
  let cov := J.subtype.dualMap.comp (dotProductEquiv k (Fin f)).toLinearMap
  let A := cov.prod restrict
  have inj : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro a ha
    have annihilates : cov a=0 := congrArg Prod.fst ha
    have restriction : restrict a=0 := congrArg Prod.snd ha
    have zeroOn (y : Y) : dot a (M.mapValue y.val)=0 := by
      let t := coords y
      have ev := congrArg (fun b : W ↦ eval t b.val) restriction
      have ident : L t=y.val := congrArg Subtype.val (coords.symm_apply_apply y)
      simpa [restrict,Fintype.linearCombination_apply,test,Algebra.smul_def,eval_linearPullback,ident,
        dot,NormalForms.mapValue] using ev
    have poly : ∑ i,a i • M.outputs i=0 := by
      apply MvPolynomial.funext
      intro x
      let z := (split.symm x).1
      let y := (split.symm x).2
      have restore : y.val+z.val=x := by rw [add_comm];exact split.apply_symm_apply x
      have delta : M.mapValue x-M.mapValue y.val∈J := restore ▸ variation z z.property y.val
      have van : dot a (M.mapValue x-M.mapValue y.val)=0 := DFunLike.congr_fun annihilates ⟨_,delta⟩
      change a ⬝ᵥ (M.mapValue x-M.mapValue y.val)=0 at van
      rw [dotProduct_sub,show a ⬝ᵥ M.mapValue y.val=0 from zeroOn y,sub_zero] at van
      rw [map_zero,show eval x (∑ i,a i • M.outputs i)=dot a (M.mapValue x) by
        simp [dot,NormalForms.mapValue,Algebra.smul_def]]
      exact van
    exact funext (Fintype.linearIndependent_iff.mp M.independent a poly)))
  have size := LinearMap.finrank_le_finrank_of_injective (f:=A) inj
  have rk : finrank k W=(finrank k Y).multichoose 2 := by
    rw [show W=homogeneousSubmodule (Fin (finrank k Y)) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin]
  simpa only [finrank_fin_fun,finrank_prod,Subspace.dual_finrank_eq,rk,cod] using size

private theorem sixVariation_dim {r s : ℕ} (four : r≤4) (small : s≤r)
    (tests : 6≤s+(4-r).multichoose 2) : r≤1 := by
  interval_cases r <;> norm_num [Nat.multichoose_eq] at * <;> omega

/-- All conjugate normal projections of a six-output endpoint lie in
one common line, for every geometric base and every odd characteristic. -/
theorem sixQuaternary_conjugateNormalLine {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 6 4)
    (indep : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0) :
    ∃ v : Vec (Alg k) 4,∀ σ : Alg k ≃ₐ[k] Alg k,
      (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E) ≤ (Alg k) ∙ v := by
  classical
  let K := Alg k
  let M := endpointNormalForms E indep
  let Z (σ : K ≃ₐ[k] K) := (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)
  choose J size var using fun σ : K ≃ₐ[k] K ↦ endpointConjugate_variationRank E two σ
  have rz (σ) : finrank K (Z σ)≤1 := sixVariation_dim ((Z σ).finrank_le.trans_eq (finrank_fin_fun K)) (size σ)
    (quaternaryOutputs_variationDimension M (Z σ) (J σ) (var σ))
  have pair (σ τ) : finrank K (Z σ⊔Z τ : Submodule K _)≤1 := by
    let D := Z σ⊔Z τ
    let L := J σ⊔J τ
    have upper (A B : Submodule K (Vec K 4)) : finrank K (A⊔B : Submodule K _)≤finrank K A+finrank K B :=
      (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq A B)
    have cap : finrank K D≤2 := (upper ..).trans (Nat.add_le_add (rz σ) (rz τ))
    have ul : finrank K L≤finrank K (J σ)+finrank K (J τ) :=
      (Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq (J σ) (J τ))
    have rc : finrank K L≤2 := ul.trans (Nat.add_le_add ((size σ).trans (rz σ)) ((size τ).trans (rz τ)))
    have dif (p) (hp : p∈D) (x) : M.mapValue (x+p)-M.mapValue x∈L := by
      obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hp
      have h₁ : M.mapValue (x+s)-M.mapValue x∈L := (show J σ≤L from le_sup_left) (var σ s hs x)
      have h₂ : M.mapValue (x+s+t)-M.mapValue (x+s)∈L := (show J τ≤L from le_sup_right) (var τ t ht (x+s))
      simpa only [sub_add_sub_cancel,add_assoc] using L.add_mem h₂ h₁
    have bound := quaternaryOutputs_variationDimension M D L dif
    change 6≤finrank K L+(4-finrank K D).multichoose 2 at bound
    change finrank K D≤1
    by_contra! h
    have d : finrank K D=2 := by omega
    rw [d] at bound
    norm_num [Nat.multichoose_eq] at bound
    omega
  by_cases all : ∀ σ,Z σ=⊥
  · refine ⟨0,fun σ ↦ ?_⟩
    change Z σ≤K ∙ 0
    rw [all σ];exact bot_le
  obtain ⟨σ,nz⟩ := not_forall.mp all
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  refine ⟨v,fun τ ↦ ?_⟩
  have eq : K ∙ v=Z σ⊔Z τ := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ((show Z σ≤Z σ⊔Z τ from le_sup_left) hv))
    (by rw [finrank_span_singleton nv];exact pair σ τ)
  change Z τ≤K ∙ v
  rw [eq];exact le_sup_right

end DimensionGrowth
