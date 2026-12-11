/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalHyperplaneCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Bounded surface sections detecting the codimension-three linear spaces in the short-section
counts for cubic fivefolds and sixfolds. Choose three smooth-section columns transverse to the
prescribed space, then project one bounded extra column onto its good open. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {K : Type} [Field K] {n : ℕ}

private def quotientFrameTest (q : Vec K n →ₗ[K] Vec K 3) : Poly K (3*n) :=
  (Matrix.of fun i j : Fin 3 ↦ rename (fun h : Fin n ↦ finProdFinEquiv (j,h))
    (functionalPolynomial ((LinearMap.proj i).comp q))).det

private theorem quotientFrameTest_value (q : Vec K n →ₗ[K] Vec K 3) (A : Fin 3 → Vec K n) :
    eval (ternaryFrameEntries A) (quotientFrameTest q) = (q.comp (ternaryFrameMap A)).toMatrix'.det := by
  rw [quotientFrameTest, RingHom.map_det]
  congr 1
  ext i j
  change eval (ternaryFrameEntries A) (rename (fun h : Fin n ↦ finProdFinEquiv (j,h))
    (functionalPolynomial ((LinearMap.proj i).comp q))) = q (ternaryFrameMap A (Pi.single j 1)) i
  rw [eval_rename,show ternaryFrameEntries A ∘ (fun h : Fin n ↦ finProdFinEquiv (j,h)) = A j from
    funext fun h ↦ by simp [ternaryFrameEntries],eval_functionalPolynomial]
  have col : ternaryFrameMap A (Pi.single j 1) = A j := by
    funext h; simp [ternaryFrameMap, mulVec, dotProduct, Pi.single_apply, mul_ite]
  rw [col]; rfl

private theorem quotientFrameTest_ne_zero (q : Vec K n →ₗ[K] Vec K 3) (sur : Function.Surjective q) :
    quotientFrameTest q ≠ 0 := by
  choose A hA using fun j : Fin 3 ↦ sur (Pi.single j 1)
  have mat : (q.comp (ternaryFrameMap A)).toMatrix' = 1 := by
    ext i j
    have col : ternaryFrameMap A (Pi.single j 1) = A j := by
      funext h; simp [ternaryFrameMap, mulVec, dotProduct, Pi.single_apply, mul_ite]
    simp only [LinearMap.toMatrix'_apply, LinearMap.comp_apply, col, hA]
    simp [Pi.single_apply, Matrix.one_apply]
  intro z
  simpa [z,mat] using quotientFrameTest_value q A

private theorem quotientFrameTest_degree (q : Vec K n →ₗ[K] Vec K 3) :
    (quotientFrameTest q).totalDegree ≤ 3 := by
  exact (totalDegree_det_le (d := 1) (M := Matrix.of fun i j : Fin 3 ↦
    rename (fun h : Fin n ↦ finProdFinEquiv (j,h)) (functionalPolynomial ((LinearMap.proj i).comp q)))
    fun i j ↦ (totalDegree_rename_le ..).trans (functionalPolynomial_hom _).totalDegree_le).trans (by simp)

private theorem smoothTransverseColumns [CharZero K] {D : ℕ} (q : Vec K n →ₗ[K] Vec K 3)
    (sur : Function.Surjective q) (P : Poly (Alg K) (3*n)) (nz : P ≠ 0) (deg : P.totalDegree ≤ D) :
    ∃ z : TernarySeeds n D, eval (ternaryFrameEntries (seedColumns (R := Alg K) z)) P ≠ 0 ∧
      Function.Bijective (q.comp (ternaryFrameMap (seedColumns (R := K) z))) := by
  let ι := algebraMap K (Alg K)
  let Q := quotientFrameTest q
  have nQ := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr (quotientFrameTest_ne_zero q sur)
  have qdeg : (MvPolynomial.map ι Q).totalDegree ≤ 3 := by
    simpa only [totalDegree,support_map_of_injective Q ι.injective] using quotientFrameTest_degree q
  obtain ⟨z,hit⟩ := boundedPolynomialValue (P*MvPolynomial.map ι Q) (mul_ne_zero nz nQ)
    ((totalDegree_mul ..).trans (Nat.add_le_add deg qdeg))
  let A := seedColumns (R := K) z
  have data : ternaryFrameEntries (seedColumns (R := Alg K) z) = fun i ↦ ((z i).val : Alg K) :=
    funext fun i ↦ by simp only [ternaryFrameEntries,seedColumns,Prod.mk.eta,Equiv.apply_symm_apply]
  rw [map_mul,← data] at hit
  have cast : ι ∘ ternaryFrameEntries A = ternaryFrameEntries (seedColumns (R := Alg K) z) :=
    funext fun i ↦ by simp [A,ternaryFrameEntries,seedColumns,ι]
  have det : (q.comp (ternaryFrameMap A)).toMatrix'.det ≠ 0 := by
    rw [← quotientFrameTest_value]
    intro zero
    exact right_ne_zero_of_mul hit (cast ▸ (MvPolynomial.map_eval ι (ternaryFrameEntries A) Q).symm.trans
      ((congrArg ι zero).trans (map_zero _)))
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  have sur' : Function.Surjective (q.comp (ternaryFrameMap A)) := by
    intro v
    obtain ⟨x,hx⟩ := onto v
    exact ⟨x,((q.comp (ternaryFrameMap A)).toMatrix'_mulVec x).symm.trans hx⟩
  exact ⟨z,left_ne_zero_of_mul hit,LinearMap.injective_iff_surjective.mpr sur',sur'⟩

private theorem extendedMap_value (L : Vec K n →ₗ[K] Vec K n) (x : Vec K n) :
    (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin (extendVec (algebraMap K (Alg K)) x) =
      extendVec (algebraMap K (Alg K)) (L x) := by
  let ι := algebraMap K (Alg K)
  rw [← L.toMatrix'_mulVec x]
  exact funext fun i ↦ (ι.map_mulVec L.toMatrix' x i).symm

private theorem infinity_pullback_cast (F : Poly K 4) :
    linearPullback (cubicInfinity (Alg K)) (geometric F) = geometric (linearPullback (cubicInfinity K) F) := by
  simp only [geometric,linearPullback_baseChange]
  let ι := algebraMap K (Alg K)
  have eq : ((cubicInfinity K).toMatrix'.map ι).mulVecLin = cubicInfinity (Alg K) := by
    apply LinearMap.toMatrix'.injective
    rw [Matrix.toMatrix'_mulVecLin]
    ext i j
    cases i using Fin.cases with
    | zero => change ι 0 = 0; exact map_zero _
    | succ i => change ι ((Pi.single j 1 : Vec K 3) i) = (Pi.single j 1 : Vec (Alg K) 3) i
                simp [Pi.single_apply,apply_ite]
  rw [eq]

set_option maxHeartbeats 800000 in
/-- The finite list is chosen before either equation and before the
space. The witness lies in a one-dimensional inverse image in the
original four surface coordinates. -/
theorem codimThree_surfaceWitness (K : Type) [Field K] [CharZero K] (n D : ℕ) (hn : 3 ≤ n) :
    ∃ maps : Finset (Vec K 4 →ₗ[K] Vec K n),
    ∀ (F : Poly K n), F.IsHomogeneous 3 → geometric F ≠ 0 →
      dimAtMost (singularCone (geometric F)) (n-3:ℕ) →
    ∀ (G : Poly (Alg K) n) (r : ℕ), G.IsHomogeneous r → 0 < r → r ≤ D →
    ∀ (W : Submodule K (Vec K n)), finrank K W + 3 = n →
      (∃ x ∈ W, eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0) →
    ∃ J ∈ maps, geoForm 3 (linearPullback J F) ∧ finrank K (W.comap J) = 1 ∧
      ∃ y : Vec K 4, y ∈ W.comap J ∧ eval (extendVec (algebraMap K (Alg K)) (J y)) G ≠ 0 := by
  classical
  obtain ⟨h,certificate⟩ := ternarySection_certificate n hn
  let family (i : TernarySeeds n h × (Fin n → Fin (D+1))) :=
    extendTernaryFrame (ternaryFrameMap (seedColumns (R := K) i.1)) (fun j ↦ ((i.2 j).val : K))
  refine ⟨Finset.univ.image family,?_⟩
  intro F hom nz sing G r hg _hr deg W dim ⟨x,hx,hit⟩
  let ι := algebraMap K (Alg K)
  obtain ⟨P,nP,dP,smooth⟩ := certificate (Alg K) (geometric F) (hom.map _) nz sing
  have cod := W.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at cod
  let b := finBasisOfFinrankEq K (Vec K n ⧸ W) (show finrank K (Vec K n ⧸ W) = 3 by omega)
  let q := b.equivFun.toLinearMap.comp W.mkQ
  have sur : Function.Surjective q := b.equivFun.surjective.comp (LinearMap.range_eq_top.mp W.range_mkQ)
  have ker (v : Vec K n) : q v = 0 ↔ v ∈ W := b.equivFun.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero W)
  obtain ⟨z,good,transverse⟩ := smoothTransverseColumns q sur P nP dP
  let T := ternaryFrameMap (seedColumns (R := K) z)
  let e := LinearEquiv.ofBijective (q.comp T) transverse
  let L := LinearMap.id (R := K) (M := Vec K n) - T.comp (e.symm.toLinearMap.comp q)
  have formula (v : Vec K n) : L v = v - T (e.symm (q v)) := rfl
  have lands (v) : L v ∈ W := (ker _).mp (by
    rw [formula,map_sub,show q (T (e.symm (q v))) = q v from e.apply_symm_apply _,sub_self])
  have fix : L x = x := by rw [formula,(ker x).mpr hx,map_zero,map_zero,sub_zero]
  let L' := (L.toMatrix'.map ι).mulVecLin
  let Q := linearPullback L' G
  have ev (v : Vec K n) : eval (extendVec ι v) Q = eval (extendVec ι (L v)) G := by
    rw [show Q = _ from rfl,eval_linearPullback,show L' (extendVec ι v) = _ from extendedMap_value L v]
  have nQ : Q ≠ 0 := by intro zero; exact hit (fix ▸ (ev x).symm.trans (zero ▸ map_zero _))
  obtain ⟨u,hu⟩ := boundedPolynomialValue Q nQ ((linearPullback_totalDegree_le L' G).trans (hg.totalDegree_le.trans deg))
  let w : Vec K n := fun i ↦ ((u i).val : K)
  let J := extendTernaryFrame T w
  have nonzero : eval (extendVec ι (L w)) G ≠ 0 := by
    rw [← ev,show extendVec ι w = fun i ↦ ((u i).val : Alg K) from funext fun i ↦ map_natCast ι _]; exact hu
  have smoothG := smooth _ good
  have surface : geoForm 3 (linearPullback J F) := by
    refine ⟨homogeneous_linearPullback J hom,?_⟩
    apply cubic_irreducible_of_linearSection (cubicInfinity (Alg K)) ((homogeneous_linearPullback J hom).map _)
    have eq : linearPullback (cubicInfinity (Alg K)) (geometric (linearPullback J F)) =
        restricted (geometric F) (seedColumns (R := Alg K) z) := by
      rw [infinity_pullback_cast,extendTernaryFrame_boundary,← restricted_eq_linearPullback,geometric,restricted_map]
      have cols : (fun j ↦ (algebraMap K (Alg K)) ∘ seedColumns (R := K) z j) =
          seedColumns (R := Alg K) z := by
        funext j i; exact map_natCast _ _
      rw [cols]; rfl
    exact eq ▸ smoothTernaryCubic_irreducible (by rw [restricted_eq_linearPullback]; exact homogeneous_linearPullback _ (hom.map _))
      (fun v hv ↦ smoothG v hv)
  have onto : Function.Surjective (q.comp J) := by
    intro v
    obtain ⟨a,ha⟩ := transverse.2 v
    exact ⟨cubicInfinity K a,by simpa only [LinearMap.comp_apply,J,extendTernaryFrame_infinity] using ha⟩
  have eqKer : W.comap J = LinearMap.ker (q.comp J) := by ext y; exact (ker (J y)).symm
  have dims := (q.comp J).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dims
  let y : Vec K 4 := Fin.cons 1 (-e.symm (q w))
  have Jy : J y = L w := by simp [J,y,extendTernaryFrame_apply,Fin.tail_cons,formula,sub_eq_add_neg]
  exact ⟨J,Finset.mem_image_of_mem family (Finset.mem_univ (z,u)),surface,eqKer ▸ (by omega),y,
    show J y ∈ W from Jy ▸ lands w,Jy.symm ▸ nonzero⟩

end DimensionGrowth
