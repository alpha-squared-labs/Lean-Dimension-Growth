/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneGraphFlag
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSpacePluckerIncidence
import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
import Mathlib.Algebra.MvPolynomial.Funext

/-! In an arbitrary Grassmann chart, iterated projective hyperplanes
supply an integral plane curve of the original degree in every prescribed
principal open. A finite coefficient test gives one open of such curves. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {s n d : ℕ}

private def fullPlaneReorder (e : Fin 3 ⊕ Fin 0 ≃ Fin n) : Fin 3 ≃ Fin n where
  toFun := fun i ↦ e (.inl i)
  invFun := Sum.elim id Fin.elim0 ∘ e.symm
  left_inv _ := by simp
  right_inv j := by obtain ⟨j,rfl⟩ := e.surjective j; cases j with | inl i => simp | inr j => exact j.elim0

/-- An integral plane curve occurs in every prescribed principal open
of any graph chart, with its original degree. -/
theorem projectivePlaneBertini_inOpen (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n)
    (hom : F.IsHomogeneous d) (irr : Irreducible F) (degree : 2≤d) (A : Poly k (3*s)) (nz : A≠0) :
    ∃ W, eval W A≠0 ∧ Irreducible (linearPullback (chartSectionMap e W) F) ∧
      (linearPullback (chartSectionMap e W) F).totalDegree=d := by
  induction s generalizing n with
  | zero =>
    obtain ⟨W,hit⟩ : ∃ W, eval W A≠0 := by
      by_contra! all
      exact nz (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
    let u := fullPlaneReorder e
    have eq : linearPullback (chartSectionMap e W) F = rename u.symm F := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,eval_rename]
      apply congrArg (fun z ↦ eval z F)
      funext j
      obtain ⟨j,rfl⟩ := e.surjective j
      cases j with
      | inl i => simp [u,fullPlaneReorder,chartSectionMap,chartVector]
      | inr i => exact i.elim0
    have ir : Irreducible (linearPullback (chartSectionMap e W) F) := eq ▸ (MulEquiv.irreducible_iff (renameEquiv k u.symm)).mpr irr
    exact ⟨W,hit,ir,(homogeneous_linearPullback _ hom).totalDegree ir.ne_zero⟩
  | succ s ih =>
    let m := ((s+1)+1)+1
    let a : Fin 3 ⊕ Fin s ≃ Fin m := finSumFinEquiv.trans (finCongr (by dsimp [m]; omega))
    let u := PlaneGraphFlag.reorder e a
    let G := rename u.symm F
    have hG : G.IsHomogeneous d := hom.rename_isHomogeneous
    have iG : Irreducible G := (MulEquiv.irreducible_iff (renameEquiv k u.symm)).mpr irr
    obtain ⟨P,np,openH⟩ := projectiveHyperplaneGraph_bertini hG iG degree
    obtain ⟨w,B,good,nb,test⟩ := PlaneGraphFlag.choose a A nz P np
    let S := linearPullback (headGraphMap w) G
    obtain ⟨T,keep,integral,full⟩ := ih a S (homogeneous_linearPullback _ hG) (openH w good).1 B nb
    let W := PlaneGraphFlag.entries a w T
    have equation : linearPullback (chartSectionMap e W) F = linearPullback (chartSectionMap a T) S := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,eval_linearPullback,show S=_ from rfl,eval_linearPullback,show G=_ from rfl,eval_rename]
      exact congrArg (fun v ↦ eval v F) (PlaneGraphFlag.composed e a w T x).symm
    exact ⟨W,test T ▸ keep,equation ▸ integral,equation ▸ full⟩

private theorem chartRestrictionFamily (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n) :
    ∃ U : Poly (Poly k (3*s)) 3, ∀ W, map (eval W) U = linearPullback (chartSectionMap e W) F := by
  let R := Poly k (3*s)
  let M := containedSpaceFrame e (X : Vec R (3*s))
  let v (j : Fin n) : Poly R 3 := ∑ i, C (M i j) * X i
  let U := aeval v (map (C : k →+* R) F)
  refine ⟨U,fun W ↦ MvPolynomial.funext fun x ↦ ?_⟩
  let ev := eval W
  let φ := eval₂Hom ev x
  have base : φ.comp (C : R →+* Poly R 3) = ev := RingHom.ext fun _ ↦ eval₂Hom_C ..
  have val (i : Fin 3) (j : Fin n) : ev (M i j) = containedSpaceFrame e W i j := by
    have eq := congrArg (fun K ↦ (K : Matrix (Fin 3) (Fin n) k) i j) (containedSpaceFrame_map ev e (X : Vec R (3*s)))
    simpa [M,ev,Function.comp_def] using eq
  have coords (j : Fin n) : φ (v j) = chartSectionMap e W x j := by
    rw [←containedSpaceFrame_value]
    simp only [v,map_sum,map_mul,show ∀ c : R, φ (C c) = ev c from fun c ↦ DFunLike.congr_fun base c,
      show ∀ i : Fin 3, φ (X i) = x i from fun i ↦ eval₂Hom_X' ..,val]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
  rw [eval_linearPullback,eval_map]
  change φ (aeval v (map (C : k →+* R) F)) = _
  rw [show φ (aeval v (map (C : k →+* R) F)) = eval₂ ev (φ ∘ v) (map (C : k →+* R) F) from _]
  · rw [show φ ∘ v = chartSectionMap e W x from funext coords,eval₂_map]
    have eq : ev.comp (C : k →+* R)=RingHom.id k := RingHom.ext fun _ ↦ eval_C ..
    rw [eq]; rfl
  · have chain : φ.comp (aeval v).toRingHom = eval₂Hom ev (φ ∘ v) := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext fun c ↦ by simp [φ,R]
      · intro i; simp
    exact DFunLike.congr_fun chain _

/-- One nonzero polynomial in the actual plane-chart parameters
ensures that every remaining section is integral of the original degree. -/
theorem projectivePlaneBertini_principalOpen (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n)
    (hom : F.IsHomogeneous d) (irr : Irreducible F) (degree : 2≤d) :
    ∃ A : Poly k (3*s), A≠0 ∧ ∀ W, eval W A≠0 →
      Irreducible (linearPullback (chartSectionMap e W) F) ∧ (linearPullback (chartSectionMap e W) F).totalDegree=d := by
  classical
  obtain ⟨U,spec⟩ := chartRestrictionFamily e F
  obtain ⟨tests,test⟩ := affineIrreducibility_tests U d (by omega)
  let T := tests.filter fun g ↦ g≠0
  let A := ∏ g∈T,g
  have nz : A≠0 := Finset.prod_ne_zero_iff.mpr fun _ hg ↦ (Finset.mem_filter.mp hg).2
  obtain ⟨W,hit,integral,full⟩ := projectivePlaneBertini_inOpen e F hom irr degree A nz
  refine ⟨A,nz,fun V hV ↦ ?_⟩
  have openVal (x : Vec k (3*s)) (hx : eval x A≠0) (f) (hf : f∈tests) : eval x f=0 ↔ f=0 := by
    by_cases zero : f=0
    · simp [zero]
    have value := Finset.prod_ne_zero_iff.mp (show (∏ g∈T,eval x g)≠0 by simpa only [A,map_prod] using hx) f
      (Finset.mem_filter.mpr ⟨hf,zero⟩)
    simp [zero,value]
  obtain ⟨degV,irrV⟩ := test k k (eval W) (eval V) (fun f hf ↦ (openVal _ hit f hf).trans (openVal _ hV f hf).symm)
    (by rwa [spec]) (by rwa [spec])
  rw [spec] at irrV degV
  exact ⟨irrV,degV⟩

end DimensionGrowth
