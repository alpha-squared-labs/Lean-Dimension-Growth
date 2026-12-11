/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentFrameCoordinates
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.TangentLatticeMinor
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.TangentResidueScale

/-! A single frame for the original points at a retained smooth residue.
The frame and its unit minor are chosen before the auxiliary curves. -/

@[expose] public noncomputable section
open NumberField Module Matrix MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

theorem tangentRank_of_clearedLifts {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) (sur : Function.Surjective red) (l : Vec k 3) (nl : l ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) (𝓞 K)) (q : 𝓞 K) (unit : red q ≠ 0)
    (lift : ∀ y : Vec (𝓞 K) 3, l ⬝ᵥ (red ∘ y) = 0 → ∃ z, A *ᵥ z = q • y) :
    2 ≤ (A.map red).rank := by
  let V := LinearMap.ker (dotProductEquiv k (Fin 3) l)
  have le : V ≤ (A.map red).mulVecLin.range := by
    intro u on
    choose y hy using fun i ↦ sur (u i)
    obtain ⟨z,hz⟩ := lift y (by rw [show red ∘ y = u from funext hy]; exact on)
    refine ⟨(red q)⁻¹ • (red ∘ z),?_⟩
    change A.map red *ᵥ ((red q)⁻¹ • (red ∘ z)) = _
    rw [mulVec_smul,← funext (red.map_mulVec A z),hz]
    funext i
    change (red q)⁻¹*red (q*y i) = u i
    rw [map_mul,inv_mul_cancel_left₀ unit,hy]
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nl)
  rw [finrank_fin_fun] at dim
  change finrank k V+1 = 3 at dim
  rw [← finrank_range_mulVecLin]
  exact (by omega : 2 ≤ finrank k V).trans (Submodule.finrank_mono le)

/-- The integral matrix has its bounded common denominator absorbed in ρ.
All local and archimedean data hence refer to the very same affine map. -/
structure TangentResidueFrame {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) (f : Poly (𝓞 K) 3) (a : Vec (𝓞 K) 3) where
  A : Matrix (Fin 3) (Fin 3) (𝓞 K)
  ρ : K
  π : 𝓞 K
  b : 𝓞 K
  row₁ : Fin 3
  row₂ : Fin 3
  U : InfinitePlace K → ℝ
  nz : ρ ≠ 0
  ram : red π = 0
  simple : π ∉ (RingHom.ker red)^2
  unit : red b ≠ 0
  scale : (b:K)*ρ = π
  tangent : (fun i ↦ red (eval a (pderiv i f))) ᵥ* A.map red = 0
  /-- A common unit at the selected prime clears the coordinates of every
  integral tangent vector, including multiples of the local uniformizer. -/
  saturated : ∃ s : 𝓞 K, red s ≠ 0 ∧ ∀ y : Vec (𝓞 K) 3,
    (fun i ↦ red (eval a (pderiv i f))) ⬝ᵥ (red ∘ y) = 0 → ∃ z, A *ᵥ z = s • y
  injective : Function.Injective (A.map (algebraMap (𝓞 K) K)).mulVec
  minor : red (boundaryFrame A row₁ row₂).det ≠ 0
  upper : ∀ v i j, v (A i j:K) ≤ U v

/-- From the absence of a short nonzero tangent vector, construct a frame
covering every actual integral point of the class. P is the norm of the
prime and Y the relative width tested for short vectors. -/
theorem retainedTangent_frame (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
    Function.Surjective red → (Fintype.card k).Prime →
    let P := ((RingHom.ker red).absNorm:ℝ)
    C < P → ∀ (f : Poly (𝓞 K) 3) (a : Vec (𝓞 K) 3) (Y : ℝ), 0 < Y → eval a f = 0 →
    let l := fun i ↦ red (eval a (pderiv i f))
    l ≠ 0 → (∀ y : Vec (𝓞 K) 3, l ⬝ᵥ (red ∘ y) = 0 →
      (∀ i, integralWidth (y i:K) Y) → y = 0) →
    ∃ F : TangentResidueFrame red f a,
      3^(finrank ℚ K)*(∏ v, (F.U v)^v.mult) ≤ C*P/Y^2 ∧
      ∀ (B : ℝ), 0 ≤ B → (∀ i, integralWidth (a i:K) B) → ∀ x : Vec (𝓞 K) 3, eval x f = 0 →
        (∀ i, red (x i) = red (a i)) → (∀ i, integralWidth (x i:K) B) →
        ∃ z : Vec (𝓞 K) 3, (∀ i, (x i:K) = (a i:K)+F.ρ*((F.A *ᵥ z) i:K)) ∧
          ∀ j, integralWidth (z j:K) (C*B/(P*Y)) := by
  classical
  obtain ⟨D,hD,columns⟩ := tangentCongruence_shortFrame K 3
  obtain ⟨S,hS,differences⟩ := tangentResidue_scaledDifferences K
  let d := finrank ℚ K
  let M := ((3:ℕ).factorial:ℝ)^d*D
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD
  let C := max (max S M) (max (3^d*D) (M^d*S))
  have sC : S ≤ C := (le_max_left ..).trans (le_max_left ..)
  have mC : M ≤ C := (le_max_right ..).trans (le_max_left ..)
  have aC : 3^d*D ≤ C := (le_max_left ..).trans (le_max_right ..)
  have wC : M^d*S ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,hS.trans sC,?_⟩
  intro k _ _ red sur hp P large f a Y pos on l smooth short
  let I := RingHom.ker red
  let : I.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have card : I.absNorm = Fintype.card k := I.absNorm_eq_natCard.trans
    ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
  have pp : 0 < P := (zero_lt_one.trans_le hS).trans (sC.trans_lt large)
  obtain ⟨A,L,ordered,one,det,tan,box,prod⟩ := columns k red hp l
  change ∏ j, L j ≤ D*(Fintype.card k:ℝ) at prod
  rw [← card] at prod
  let ι := algebraMap (𝓞 K) K
  have nz : A.det ≠ 0 := fun e ↦ det ((ι.map_det A).symm.trans (by rw [e,map_zero]))
  obtain ⟨q,hq,bq,coords⟩ := tangentFrame_integralCoordinates red l smooth A nz tan L
    (fun j ↦ zero_lt_one.trans_le (one j)) box D prod
  have smallq : q < Fintype.card k := by
    rw [← card]
    exact Nat.cast_lt.mp (show (q:ℝ) < (I.absNorm:ℝ) from bq.trans_lt (mC.trans_lt large))
  have uq : red (q:𝓞 K) ≠ 0 := by
    rw [map_natCast]
    intro e
    let φ := ZMod.ringEquivOfPrime k hp rfl
    have van : (q:ZMod (Fintype.card k)) = 0 := φ.injective (by simpa using e)
    exact smallq.not_ge (Nat.le_of_dvd hq ((ZMod.natCast_eq_zero_iff ..).mp van))
  have lift (y : Vec (𝓞 K) 3) (hy : l ⬝ᵥ (red ∘ y) = 0) : ∃ z, A *ᵥ z = (q:𝓞 K) • y := by
    let W (i : Fin 3) (v : InfinitePlace K) := v (y i:K)^d
    have nonneg (i v) : 0 ≤ W i v := pow_nonneg (apply_nonneg ..) _
    let R := ∑ i, ∑ v, W i v
    have size (i v) : W i v ≤ R := (Finset.single_le_sum (fun w _ ↦ nonneg i w) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg (fun w _ ↦ nonneg j w)) (Finset.mem_univ i))
    obtain ⟨z,eq,_⟩ := coords y hy R (Finset.sum_nonneg (fun j _ ↦ Finset.sum_nonneg fun w _ ↦ nonneg j w))
      (fun i ↦ ⟨(y i).property,size i⟩)
    exact ⟨z,eq⟩
  obtain ⟨σ,i,j,minor⟩ := tangentLattice_unitMinor red A (tangentRank_of_clearedLifts red sur l smooth A q uq lift)
  obtain ⟨ρ,π,b,nρ,ram,simple,unit,eqρ,scaled⟩ := differences I (NeZero.ne I) (sC.trans_lt large)
  let A' := A.submatrix id σ
  let U := (L 2)^((d:ℝ)⁻¹)
  have posU : 0 ≤ U := Real.rpow_nonneg (zero_le_one.trans (one _)) _
  have power : U^d = L 2 := Real.rpow_inv_natCast_pow (zero_le_one.trans (one _)) finrank_pos.ne'
  have tangent' : l ᵥ* A'.map red = 0 := funext fun t ↦ congrFun tan (σ t)
  have injective : Function.Injective (A.map ι).mulVec := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  have kn : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let F : TangentResidueFrame red f a := {
    A := A', ρ := ρ/(q:K), π := π, b := b*(q:𝓞 K), row₁ := i, row₂ := j, U := fun _ ↦ U
    nz := div_ne_zero nρ kn, ram := ram, simple := simple, unit := by rw [map_mul]; exact mul_ne_zero unit uq
    scale := by change algebraMap (𝓞 K) K (b*q) * (ρ/(q:K)) = _; rw [map_mul,map_natCast]; field_simp; linear_combination eqρ
    tangent := tangent', minor := minor
    saturated := ⟨q,uq,fun y hy ↦ by
      obtain ⟨z,hz⟩ := lift y hy
      exact ⟨z ∘ σ,by simpa [A',submatrix_mulVec_equiv,Function.comp_assoc] using hz⟩⟩
    injective := by
      intro u w e
      change (A.map ι).submatrix id σ *ᵥ u = (A.map ι).submatrix id σ *ᵥ w at e
      simp only [submatrix_mulVec_equiv,Function.comp_id] at e
      exact funext fun t ↦ by simpa using congrFun (injective e) (σ t)
    upper := fun v r t ↦ le_of_pow_le_pow_left₀ finrank_pos.ne' posU
      (((box r (σ t)).2 v).trans ((ordered (by omega : σ t ≤ 2)).trans_eq power.symm)) }
  have lower (t : Fin 3) : Y ≤ L t := by
    by_contra! lt
    have zero := short (A.col t) (congrFun tan t)
      (fun i ↦ ⟨(A i t).property,fun v ↦ ((box i t).2 v).trans lt.le⟩)
    have colzero : (A.map ι).col t = 0 := funext fun i ↦ by
      change ι (A.col t i) = 0; rw [zero]; exact map_zero _
    exact ((linearIndependent_col_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))).ne_zero t) colzero
  refine ⟨F,?_,?_⟩
  · change 3^d*(∏ v : InfinitePlace K, U^v.mult) ≤ C*P/Y^2
    rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,power]
    apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    have h : Y*Y*L 2 ≤ ∏ i, L i := by
      rw [Fin.prod_univ_three]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul (lower 0) (lower 1) pos.le (zero_le_one.trans (one _))) (zero_le_one.trans (one 2))
    calc
      3^d*L 2*Y^2 = 3^d*(Y*Y*L 2) := by ring
      _ ≤ 3^d*(D*P) := mul_le_mul_of_nonneg_left (h.trans prod) (by positivity)
      _ ≤ C*P := (mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right aC pp.le)
  · intro B hB wa x fx same wx
    obtain ⟨y,point,linear,wy⟩ := scaled 3 f a x B hB on fx (fun i ↦ by simp [I,RingHom.mem_ker,same]) wa wx
    have tangentY : l ⬝ᵥ (red ∘ y) = 0 := by
      simpa only [I,RingHom.mem_ker,jetLinear,map_sum,map_mul,l,dotProduct,Function.comp_apply] using linear
    obtain ⟨z,back,wz⟩ := coords y tangentY (S*B/P) (div_nonneg (mul_nonneg (zero_le_one.trans hS) hB) pp.le) wy
    refine ⟨z ∘ σ,fun i ↦ ?_,fun t ↦ ⟨(z (σ t)).property,fun v ↦ ?_⟩⟩
    · have reindex : A' *ᵥ (z ∘ σ) = (q:𝓞 K) • y := by
        simpa [A',submatrix_mulVec_equiv,Function.comp_assoc] using back
      change (x i:K) = (a i:K) + (ρ/(q:K))*((A' *ᵥ (z ∘ σ)) i:K)
      rw [reindex,point,Pi.smul_apply,smul_eq_mul]
      change _ = (a i:K) + (ρ/(q:K))*ι ((q:𝓞 K)*y i)
      rw [map_mul,map_natCast]
      field_simp
      rfl
    · apply ((wz (σ t)).2 v).trans
      change M^d*(S*B/P)/L (σ t) ≤ _
      calc
        _ ≤ M^d*(S*B/P)/Y := div_le_div_of_nonneg_left (by positivity) pos (lower _)
        _ = (M^d*S)*B/(P*Y) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right wC hB) (mul_nonneg pp.le pos.le)

end DimensionGrowth
