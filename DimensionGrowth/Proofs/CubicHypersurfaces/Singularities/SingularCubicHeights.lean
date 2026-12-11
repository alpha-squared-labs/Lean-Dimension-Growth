/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicPoint
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeSiegel
import TauCeti.NumberTheory.Height.Evaluation

/-! A common integral scale for the three binary cubics of the projection
from a possibly nonintegral affine singularity. All constants are chosen
before the plane cubic, its singularity and the integral box. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module Height
namespace DimensionGrowth

theorem constant_times_power_bound (C a : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ B ≥ (2:ℝ), C*B^a ≤ B^A := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨s + max 1 a,by linarith [le_max_left (1:ℝ) a,(Nat.cast_nonneg s : 0 ≤ (s:ℝ))],?_⟩
  intro B hB
  rw [Real.rpow_add (by linarith : 0 < B),Real.rpow_natCast]
  exact mul_le_mul (hs.le.trans (pow_le_pow_left₀ (by norm_num) hB _))
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right ..)) (Real.rpow_nonneg (by linarith) _) (by positivity)

theorem affineTuple_height_bound {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Vec K n) {T : ℝ}
    (bound : ∀ i, mulHeight₁ (x i) ≤ T) : mulHeight (Fin.snoc x 1) ≤ T^n := by
  calc
    _ ≤ ∏ i, mulHeight₁ (Fin.snoc x 1 i) := (mulHeight_le_mulHeightAff _).trans (mulHeightAff_le_prod_mulHeight₁ _)
    _ = ∏ i, mulHeight₁ (x i) := by rw [Fin.prod_univ_castSucc]; simp
    _ ≤ ∏ _ : Fin n, T := Finset.prod_le_prod₀ (fun i _ ↦ (mulHeight₁_pos _).le) (fun i _ ↦ bound i)
    _ = _ := Fin.prod_const n T

/-- The affine height of the original coefficient tuple also controls the
joint tuple of coefficients and the unique affine singularity. -/
theorem singularCubic_inputHeights (K : Type) [Field K] [NumberField K] (a : ℝ) (ha : 1 ≤ a) :
    ∃ D ≥ (1:ℝ), ∀ (B : ℝ) (f : Poly K 2), 2 ≤ B → f.totalDegree = 3 →
      Irreducible (geometric f) → (singularCone (geometric f)).Nonempty →
      largeCoefficients f (B^a) → ∃ v ∈ singularCone f,
        mulHeight (Fin.snoc (Fin.append (binaryCubicCoefficients f) v) 1) ≤ B^D ∧
        mulHeight (Fin.snoc v 1) ≤ B^D := by
  obtain ⟨c,b,hc,hb,point⟩ := singularPlaneCubic_pointHeight K
  obtain ⟨w,hw,absorb⟩ := constant_times_power_bound c (a*16*b)
  let u := max a w
  refine ⟨u*18,by dsimp [u]; linarith [le_max_right a w],?_⟩
  intro B f hB deg irr ex coeff
  have unit : 1 ≤ B := by linarith
  have pos : 0 < B := by linarith
  have high := Real.one_le_rpow unit (zero_le_one.trans ha)
  let t := binaryCubicCoefficients f
  have hcoef (i) : mulHeight₁ (t i) ≤ B^a := by
    by_cases mem : binaryCubicExponent i ∈ f.support
    · obtain ⟨int,sz⟩ := coeff _ mem
      let z : Fin 2 → 𝓞 K := ![⟨t i,int⟩,1]
      let R := (B^a)^((finrank ℚ K:ℝ)⁻¹)
      have hR : 1 ≤ R := Real.one_le_rpow high (by positivity)
      have eq : R^finrank ℚ K = B^a := Real.rpow_inv_natCast_pow (zero_le_one.trans high) finrank_pos.ne'
      have bound (j : Fin 2) (v : InfinitePlace K) : v (z j : K) ≤ R := by
        fin_cases j
        · exact le_of_pow_le_pow_left₀ finrank_pos.ne' (zero_le_one.trans hR) ((sz v).trans_eq eq.symm)
        · simpa [z] using hR
      rw [mulHeight₁_eq_mulHeight]
      have cast : (fun j ↦ (z j : K)) = ![t i,1] := by funext j; fin_cases j <;> rfl
      simpa only [cast] using (tupleHeight_le_house z hR bound).trans_eq eq
    · simpa [t,binaryCubicCoefficients,notMem_support_iff.mp mem] using high
  have ht := affineTuple_height_bound t hcoef
  obtain ⟨v,hv,p⟩ := point f deg irr ex
  have pv (i) : mulHeight₁ (v i) ≤ B^w := (p i).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mulHeight_pos _).le ht hb.le) hc.le).trans
        (by rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_mul pos.le]; exact absorb B hB))
  have all (j : Fin (16+2)) : mulHeight₁ (Fin.append t v j) ≤ B^u := by
    cases j using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (hcoef i).trans (Real.rpow_le_rpow_of_exponent_le unit (le_max_left ..))
    | right i => rw [Fin.append_right]; exact (pv i).trans (Real.rpow_le_rpow_of_exponent_le unit (le_max_right ..))
  refine ⟨v,hv,?_,?_⟩
  · exact (affineTuple_height_bound _ all).trans_eq (Real.rpow_mul_natCast pos.le u 18).symm
  · have le : w*2 ≤ u*18 := by dsimp [u]; linarith [le_max_right a w]
    exact (affineTuple_height_bound v pv).trans ((Real.rpow_mul_natCast pos.le w 2).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le unit le))

private def parameterFamily : Fin 3 → Poly (Poly ℤ 18) 2 :=
  let f := MvPolynomial.map (rename (Fin.castAdd 2)).toRingHom binaryCubicFamily
  let v (i : Fin 2) : Poly ℤ 18 := X (i.natAdd 16)
  let g := affineTranslate v f
  singularCubicParameters v (homogeneousComponent 2 g) (homogeneousComponent 3 g)

private theorem map_component {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (f : Poly R n) (m : ℕ) : MvPolynomial.map φ (homogeneousComponent m f) = homogeneousComponent m (MvPolynomial.map φ f) := by
  ext e
  simp only [coeff_map,coeff_homogeneousComponent]
  split <;> simp

private theorem parameterFamily_specialize {K : Type} [Field K] (f : Poly K 2) (deg : f.totalDegree ≤ 3)
    (v : Vec K 2) (i : Fin 3) :
    let φ := eval₂Hom (Int.castRingHom K) (Fin.append (binaryCubicCoefficients f) v)
    let g := affineTranslate v f
    MvPolynomial.map φ (parameterFamily i) =
      singularCubicParameters v (homogeneousComponent 2 g) (homogeneousComponent 3 g) i := by
  let t := binaryCubicCoefficients f
  let φ := eval₂Hom (Int.castRingHom K) (Fin.append t v)
  have r : φ.comp (rename (Fin.castAdd 2)).toRingHom = eval₂Hom (Int.castRingHom K) t := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [φ]
    · intro j; simp [φ]
  have orig := binaryCubicFamily_specialize f deg
  have coord (i : Fin 2) : φ (X (i.natAdd 16)) = v i := by simp [φ]
  let V (i : Fin 2) : Poly ℤ 18 := X (i.natAdd 16)
  have spec : MvPolynomial.map φ (affineTranslate V (MvPolynomial.map (rename (Fin.castAdd 2)).toRingHom binaryCubicFamily)) =
      affineTranslate v f := by
    rw [affineTranslate_map,map_map,r,orig]
    exact congrArg (fun u ↦ affineTranslate u f) (funext coord)
  change MvPolynomial.map φ _ = _
  cases i using Fin.lastCases with
  | last => simp only [parameterFamily,singularCubicParameters,Fin.snoc_last,map_component,spec,V] at *
  | cast i =>
    simp only [parameterFamily,singularCubicParameters,Fin.snoc_castSucc,map_sub,map_mul,map_C,map_X,map_component,coord,spec,V] at *

/-- After a single common scalar multiplication all three binary cubics
have integral coefficients of polynomial size in the original affine box. -/
theorem singularCubicParameters_scale (K : Type) [Field K] [NumberField K] (D : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ (B : ℝ) (f : Poly K 2) (v : Vec K 2), 2 ≤ B → f.totalDegree = 3 →
      mulHeight (Fin.snoc (Fin.append (binaryCubicCoefficients f) v) 1) ≤ B^D →
      let p := affineTranslate v f
      let forms := singularCubicParameters v (homogeneousComponent 2 p) (homogeneousComponent 3 p)
      ∃ s : Kˣ, ∀ i, largeCoefficients ((s:K) • forms i) (B^A) := by
  classical
  let slots := (finProdFinEquiv (m := 3) (n := 16)).symm
  let P (j : Fin 48) := (parameterFamily (slots j).1).coeff (binaryCubicExponent (slots j).2)
  choose c b hc hb using fun j ↦ parameterHeight (K := K) (P j)
  obtain ⟨m,hm,balance⟩ := balancedIntegralTuple K
  obtain ⟨A,hA,power⟩ := constant_times_power_bound (m*∏ j,c j) (D*(∑ j,b j))
  refine ⟨A,hA,?_⟩
  intro B f v hB deg joint p forms
  let t := Fin.append (binaryCubicCoefficients f) v
  let y (j : Fin 48) := (forms (slots j).1).coeff (binaryCubicExponent (slots j).2)
  have val (j) : y j = aeval t (P j) := by
    have eq := congrArg (fun g : Poly K 2 ↦ g.coeff (binaryCubicExponent (slots j).2))
      (parameterFamily_specialize f deg.le v (slots j).1)
    exact eq.symm.trans (coeff_map ..)
  have pos : 0 < B := by linarith
  have hy : mulHeight y ≤ (∏ j,c j)*B^(D*(∑ j,b j)) := calc
    _ ≤ ∏ j, mulHeight₁ (y j) := (mulHeight_le_mulHeightAff _).trans (mulHeightAff_le_prod_mulHeight₁ _)
    _ ≤ ∏ j, (c j*(B^D)^(b j)) := Finset.prod_le_prod₀ (fun j _ ↦ (mulHeight₁_pos _).le) (fun j _ ↦ by
      rw [val]; exact (hb j t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulHeight_pos _).le joint _) (hc j).le))
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Real.rpow_mul_natCast pos.le]
  obtain ⟨s,box⟩ : ∃ s : Kˣ, s • y ∈ integralBox K 48 (m*mulHeight y) := by
    by_cases nz : y = 0
    · refine ⟨1,?_⟩
      simp only [nz,smul_zero,mulHeight_zero,mul_one]
      exact ⟨fun _ ↦ isIntegral_zero,fun i w ↦ by
        change w (0:K)^finrank ℚ K ≤ m; rw [map_zero,zero_pow finrank_pos.ne']; linarith⟩
    · exact balance _ y nz
  refine ⟨s,fun i e mem ↦ ?_⟩
  have support : e ∈ (forms i).support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro h
    exact MvPolynomial.mem_support_iff.mp mem (by simp [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,h])
  have hom := singularCubicParameters_homogeneous (homogeneousComponent_mem 2 p) (homogeneousComponent_mem 3 p) v i
  obtain ⟨j,rfl⟩ := binaryCubicExponent_covers hom.totalDegree_le support
  let o := slots.symm (i,j)
  have same : (((s:K) • forms i).coeff (binaryCubicExponent j)) = (s • y) o := by
    simp only [y,o,Equiv.apply_symm_apply,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,Pi.smul_apply,Units.smul_def,smul_eq_mul]
  rw [same]
  refine ⟨box.1 o,fun w ↦ (box.2 o w).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hm)).trans ((mul_assoc ..).symm.le.trans (power B hB))

end DimensionGrowth
