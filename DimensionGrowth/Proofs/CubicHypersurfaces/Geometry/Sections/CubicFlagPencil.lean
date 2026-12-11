/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneFlagExtensions
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.IntegralPlaneSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A pencil of hyperplane sections in a projective four-space. One
geometrically integral member permits a bounded choice of its parameter,
including when the base plane carries a nonreduced plane cubic. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

/-- An integral cubic contains an integral plane section. Its three
coordinate polars are independent even for a singular plane cubic. -/
theorem integralCubic_effective_lower (hn : 3 ≤ n) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) : 3 ≤ effective F := by
  obtain ⟨_,planes⟩ := boundedIntegral_planeCubic n hn
  obtain ⟨a,b,c,plane⟩ := planes k F hom irr
  let cols : Fin 3 → Vec k n := ![fun i ↦ ((a i).val:k),fun i ↦ ((b i).val:k),fun i ↦ ((c i).val:k)]
  let T := ternaryFrameMap cols
  have geo : Irreducible (linearPullback T F) := (restricted_eq_linearPullback F cols) ▸ plane
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have inj : Function.Injective (D.comp T) := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro z hz
    apply ternaryCubic_noVertex (homogeneous_linearPullback T hom) geo
    change polar (linearPullback T F) z = 0
    rw [polar_linearPullback,show polar F (T z) = 0 from hz,map_zero]
  have le := Submodule.finrank_mono (LinearMap.range_comp_le_range T D)
  rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun] at le
  have image : D.range = Submodule.span k (Set.range fun i ↦ pderiv i F) := Fintype.range_linearCombination k _
  rwa [effective,← image]

/-- A single integral extension forces both hypotheses on the base
plane of a pencil. The original vertex on that plane maps into the
at-most-one-dimensional vector vertex of the integral cubic surface. -/
theorem planeConditions_of_integralExtension {F : Poly k n} (hom : F.IsHomogeneous 3)
    (T : Vec k 3 →ₗ[k] Vec k n) (w : Vec k n)
    (good : Irreducible (linearPullback (extendTernaryFrame T w) F)) :
    linearPullback T F ≠ 0 ∧
      finrank k ((LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))).comap T) ≤ 1 := by
  let E := cubicInfinity k
  let J := extendTernaryFrame T w
  let G := linearPullback J F
  have hg := homogeneous_linearPullback J hom
  have inj : Function.Injective E := fun _ _ eq ↦ funext fun j ↦ congrFun eq j.succ
  have rank := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  obtain ⟨v,⟨z,hz⟩,nz⟩ := irreducibleCubic_properHyperplane G hg good E.range rank
  refine ⟨fun zero ↦ nz ?_,?_⟩
  · rw [← hz,← eval_linearPullback,show linearPullback E G = linearPullback T F from extendTernaryFrame_boundary ..,
      zero,map_zero]
  let V := (LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))).comap T
  let W := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i G))
  have inside : V.map E ≤ W := by
    rintro _ ⟨v,hv,rfl⟩
    change polar (linearPullback J F) (E v) = 0
    rw [polar_linearPullback,show J (E v) = T v from extendTernaryFrame_infinity ..,
      show polar F (T v) = 0 from hv,map_zero]
  have low : 3 ≤ effective G := integralCubic_effective_lower (by decide : 3 ≤ 4) hg good
  have high : effective G + finrank k W = 4 := (vertex_kernel_rank G).2
  have le : finrank k V ≤ finrank k W := (Submodule.equivMapOfInjective E inj V).finrank_eq.trans_le (Submodule.finrank_mono inside)
  exact le.trans (show finrank k W ≤ 1 by omega)

/-- Parameter t corresponds to the hyperplane with second coordinate t
times the first. The omitted member at infinity is not used by the grid. -/
def cubicFlagBase (k : Type) [Field k] : Vec k 3 →ₗ[k] Vec k 5 where
  toFun z := Fin.cons 0 (Fin.cons 0 z)
  map_add' x y := by
    funext i; cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases <;> simp
  map_smul' a x := by
    funext i; cases i using Fin.cases with
    | zero => simp
    | succ j => cases j using Fin.cases <;> simp

def cubicFlagPencil (t : k) : Vec k 4 →ₗ[k] Vec k 5 :=
  extendTernaryFrame (cubicFlagBase k) (Fin.cons 1 (Fin.cons t 0))

omit [IsAlgClosed k] [CharZero k] in
theorem cubicFlagPencil_apply (t : k) (x : Vec k 4) :
    cubicFlagPencil t x = Fin.cons (x 0) (Fin.cons (t*x 0) (Fin.tail x)) := by
  funext i; cases i using Fin.cases with
  | zero => simp [cubicFlagPencil,extendTernaryFrame_apply,cubicFlagBase]
  | succ j => cases j using Fin.cases <;> simp [cubicFlagPencil,extendTernaryFrame_apply,cubicFlagBase,mul_comm]

omit [IsAlgClosed k] [CharZero k] in
theorem cubicFlagPencil_range (t : k) (y : Vec k 5) :
    y ∈ LinearMap.range (cubicFlagPencil t) ↔ y 1 = t*y 0 := by
  constructor
  · rintro ⟨x,rfl⟩; simp [cubicFlagPencil_apply]
  · intro eq
    refine ⟨Fin.cons (y 0) (Fin.tail (Fin.tail y)),?_⟩
    rw [cubicFlagPencil_apply]
    simp only [Fin.cons_zero,Fin.tail_cons,← eq]
    change Fin.cons (y 0) (Fin.cons (Fin.tail y 0) (Fin.tail (Fin.tail y))) = y
    rw [Fin.cons_self_tail,Fin.cons_self_tail]

omit [CharZero k] in
private theorem samePencilMember (F : Poly k 5) (hom : F.IsHomogeneous 3) (t a : k) (z : Vec k 3)
    (good : Irreducible (linearPullback (extendTernaryFrame (cubicFlagBase k)
      (Fin.cons a (Fin.cons (a*t) z))) F)) : Irreducible (linearPullback (cubicFlagPencil t) F) := by
  let L := extendTernaryFrame (cubicInfinity k) (Fin.cons a z)
  apply cubic_irreducible_of_linearSection L (homogeneous_linearPullback _ hom)
  have eq : linearPullback L (linearPullback (cubicFlagPencil t) F) =
      linearPullback (extendTernaryFrame (cubicFlagBase k) (Fin.cons a (Fin.cons (a*t) z))) F := by
    apply MvPolynomial.funext
    intro v
    simp only [eval_linearPullback]
    apply congrArg (fun y : Vec k 5 ↦ eval y F)
    funext i
    cases i using Fin.cases with
    | zero => simp [L,cubicFlagPencil,cubicFlagBase,cubicInfinity,extendTernaryFrame_apply]
    | succ j => cases j using Fin.cases <;>
        simp [L,cubicFlagPencil,cubicFlagBase,cubicInfinity,extendTernaryFrame_apply,Fin.tail,
          Pi.smul_apply,smul_eq_mul]; ring
  exact eq ▸ good

/-- Uniform in the field and in every coefficient of F. The certificate
is a univariate polynomial in the actual affine pencil parameter. -/
theorem cubicFlagPencil_certificate :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 5),
      F.IsHomogeneous 3 → (∃ t : k, Irreducible (linearPullback (cubicFlagPencil t) F)) →
      ∃ Q : Poly k 1, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ t : k, eval (fun _ ↦ t) Q ≠ 0 →
        Irreducible (linearPullback (cubicFlagPencil t) F) := by
  obtain ⟨D,cert⟩ := planeExtension_certificate 5 (by decide)
  refine ⟨D,?_⟩
  intro k _ _ _ F hom ⟨t₀,good⟩
  let T := cubicFlagBase k
  obtain ⟨proper,vertex⟩ := planeConditions_of_integralExtension hom T (Fin.cons 1 (Fin.cons t₀ 0)) good
  obtain ⟨P,np,degree,test⟩ := cert k F hom (cubic_irreducible_of_linearSection _ hom good) T proper vertex
  obtain ⟨w,hw⟩ : ∃ w, eval w (P*X (0 : Fin 5)) ≠ 0 := by
    by_contra! zero
    exact mul_ne_zero np (X_ne_zero _) (MvPolynomial.funext fun v ↦ (zero v).trans (map_zero _).symm)
  rw [map_mul,eval_X] at hw
  let a := w 0
  let b := w 1
  let z := Fin.tail (Fin.tail w)
  let φ : Fin 5 → Poly k 1 := Fin.cons (C a) (Fin.cons (C a * X 0) (fun j ↦ C (z j)))
  let Q := aeval φ P
  have val (t : k) : eval (fun _ ↦ t) Q = eval (Fin.cons a (Fin.cons (a*t) z)) P := by
    change aeval (R := k) (fun _ : Fin 1 ↦ t) (aeval φ P) = _
    rw [comp_aeval_apply]
    apply congrArg (fun v : Vec k 5 ↦ eval v P)
    funext i; cases i using Fin.cases with
    | zero => simp [φ]
    | succ j => cases j using Fin.cases <;> simp [φ]
  have original : Fin.cons a (Fin.cons (a*(b/a)) z) = w := by
    have nz : a ≠ 0 := right_ne_zero_of_mul hw
    have eq : a*(b/a) = b := by field_simp
    rw [eq]
    change Fin.cons (w 0) (Fin.cons (Fin.tail w 0) (Fin.tail (Fin.tail w))) = w
    rw [Fin.cons_self_tail,Fin.cons_self_tail]
  have nq : Q ≠ 0 := by
    intro zero; apply left_ne_zero_of_mul hw
    rw [← original,← val,zero,map_zero]
  have bound : Q.totalDegree ≤ D := by
    refine ((totalDegree_aeval_le (D := 1) P ?_).trans_eq (mul_one _)).trans degree
    intro i _; cases i using Fin.cases with
    | zero => simp [φ]
    | succ j => cases j using Fin.cases with
      | zero => exact (totalDegree_mul ..).trans (by simp)
      | succ l => simp [φ]
  exact ⟨Q,nq,bound,fun t hit ↦ samePencilMember F hom t a z (test _ ((val t) ▸ hit))⟩

private theorem cubicFlagPencil_map {K E : Type} [Field K] [Field E] (ι : K →+* E) (t : K) :
    ((cubicFlagPencil t).toMatrix'.map ι).mulVecLin = cubicFlagPencil (ι t) := by
  apply LinearMap.toMatrix'.injective
  rw [Matrix.toMatrix'_mulVecLin]
  ext i j
  simp only [Matrix.map_apply,LinearMap.toMatrix'_apply,cubicFlagPencil_apply]
  cases i using Fin.cases with
  | zero => simp [Pi.single_apply]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp [Pi.single_apply]
      split_ifs <;> simp
    | succ i => simp [Fin.tail,Pi.single_apply]

/-- The coordinate pencil can be specialized over the original field
even if the initial integral member is known only over its algebraic closure. -/
theorem cubicFlagPencil_boundedParameter :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (F : Poly K 5), F.IsHomogeneous 3 →
      (∃ t : Alg K, Irreducible (linearPullback (cubicFlagPencil t) (geometric F))) →
      ∃ a : Fin (D+1), geoForm 3 (linearPullback (cubicFlagPencil ((a.val):K)) F) := by
  obtain ⟨D,chooseCert⟩ := cubicFlagPencil_certificate
  refine ⟨D,?_⟩
  intro K _ _ F hom good
  let ι := algebraMap K (Alg K)
  obtain ⟨Q,nz,deg,test⟩ := chooseCert (Alg K) (geometric F) (hom.map ι) good
  obtain ⟨a,hit⟩ := boundedPolynomialValue Q nz deg
  let t := ((a 0).val:K)
  have ht : ι t = ((a 0).val:Alg K) := map_natCast ι _
  refine ⟨a 0,homogeneous_linearPullback _ hom,?_⟩
  change Irreducible (MvPolynomial.map ι (linearPullback (cubicFlagPencil t) F))
  rw [linearPullback_baseChange,cubicFlagPencil_map,ht]
  have coords : (fun i ↦ ((a i).val:Alg K)) = fun _ ↦ ((a 0).val:Alg K) :=
    funext fun i ↦ by rw [Subsingleton.elim i (0 : Fin 1)]
  exact test _ (coords ▸ hit)

theorem cubicFlagPencil_of_groundMember :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (F : Poly K 5), F.IsHomogeneous 3 →
      (∃ t : K, geoForm 3 (linearPullback (cubicFlagPencil t) F)) →
      ∃ a : Fin (D+1), geoForm 3 (linearPullback (cubicFlagPencil (a.val:K)) F) := by
  obtain ⟨D,grid⟩ := cubicFlagPencil_boundedParameter
  refine ⟨D,?_⟩
  rintro K _ _ F hom ⟨t,_,good⟩
  apply grid K F hom
  use algebraMap K (Alg K) t
  change Irreducible (MvPolynomial.map _ (linearPullback _ F)) at good
  rwa [linearPullback_baseChange,cubicFlagPencil_map] at good

end DimensionGrowth
