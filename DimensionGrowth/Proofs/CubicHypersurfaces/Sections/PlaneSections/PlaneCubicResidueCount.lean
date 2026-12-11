/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveDeterminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicMonomialWidths
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection

/-! The small auxiliary cubic in a projective residue class. Its nine
columns are evaluated on the integral representatives in their given
coordinate widths over the original number field. -/

public noncomputable section
open MvPolynomial Matrix NumberField Module
namespace DimensionGrowth

variable {K k : Type} [Field K] [NumberField K] [Field k]

/-- A strict comparison between the determinant's archimedean norm bound
and its prescribed prime power forces it to vanish in the original ring. -/
theorem smoothPlaneCurve_det_zero {m t δ : ℕ} (red : 𝓞 K →+* k)
    (surj : Function.Surjective red) (hp : RingHom.ker red ≠ ⊥)
    (F : Poly (𝓞 K) 3) (hom : F.IsHomogeneous δ) (x : Fin m → Vec (𝓞 K) 3)
    (on : ∀ i, eval (x i) F = 0) (b : Vec k 3) (nb : b ≠ 0)
    (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b)
    (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red F)) ≠ 0)
    (p : Fin m → Poly (𝓞 K) 3) (deg : ∀ l, (p l).IsHomogeneous t)
    (U : Fin m → ℝ) (nonneg : ∀ l, 0 ≤ U l)
    (size : ∀ i l, integralWidth (eval (x i) (p l) : K) (U l))
    (budget : (m.factorial:ℝ)^finrank ℚ K * ∏ l, U l < ((RingHom.ker red).absNorm:ℝ)^(m.choose 2)) :
    (of fun i l ↦ eval (x i) (p l)).det = 0 := by
  classical
  let A := of fun i l ↦ eval (x i) (p l)
  let ι := algebraMap (𝓞 K) K
  have width := integralDet_rowWidths (A.map ι).transpose U nonneg (fun l i ↦ size i l)
  have detmap : (A.map ι).det = (A.det : K) := (ι.map_det A).symm
  rw [det_transpose,detmap,Fintype.card_fin] at width
  have bound := norm_le_relativeWidth (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun l _ ↦ nonneg l)) A.det width
  by_contra nz
  have npos : 0 < (Ideal.span {A.det}).absNorm :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nz))
  have localBound := smoothProjectivePlaneCurve_det red surj hp F hom x on b nb repr smooth p deg
  have le := Nat.le_of_dvd npos (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr localBound)))
  rw [map_pow] at le
  exact (not_lt_of_ge (show ((Ideal.span {A.det}).absNorm : ℝ) ≥ ((RingHom.ker red).absNorm : ℝ)^(m.choose 2)
    by exact_mod_cast le)) (bound.trans_lt budget)

/-- Original archimedean widths multiply with the exponents of an integral monomial. -/
theorem integralMonomial_width {n : ℕ} (W : Vec ℝ n) (x : Vec (𝓞 K) n)
    (hx : ∀ i, integralWidth (x i : K) (W i)) (a : Fin n →₀ ℕ) :
    integralWidth (eval x (monomial a 1) : K) (monomialWidth W a) := by
  refine ⟨(eval x (monomial a 1)).property,fun v ↦ ?_⟩
  rw [eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  change v ((algebraMap (𝓞 K) K) _)^finrank ℚ K ≤ _
  simp only [map_prod,map_pow,← Finset.prod_pow,monomialWidth]
  apply Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
  intro i _
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (pow_nonneg (apply_nonneg ..) _) ((hx i).2 v) _

/-- In a rectangular box, a single smooth projective residue class of a
smooth plane cubic contributes at most nine distinct directions once the
prime norm to the power 36 exceeds the nine-column width budget. -/
theorem smoothCubic_residueClass_card (red : 𝓞 K →+* k) (surj : Function.Surjective red)
    (hp : RingHom.ker red ≠ ⊥) (F : Poly (𝓞 K) 3) (hom : F.IsHomogeneous 3)
    (irr : Irreducible (MvPolynomial.map (algebraMap (𝓞 K) K) F))
    (smoothK : singularCone (MvPolynomial.map (algebraMap (𝓞 K) K) F) ⊆ {0})
    (W : Vec ℝ 3) (pos : ∀ i, 0 < W i)
    (budget : (Nat.factorial 9 : ℝ)^finrank ℚ K * (∏ i, W i)^9 < ((RingHom.ker red).absNorm:ℝ)^36)
    (S : Finset (Point K 3)) (x : S → Vec (𝓞 K) 3)
    (lifts : ∀ y, ∃ t : K, t ≠ 0 ∧ (algebraMap (𝓞 K) K) ∘ x y = t • y.val.rep)
    (size : ∀ y i, integralWidth (x y i : K) (W i)) (on : ∀ y, eval (x y) F = 0)
    (b : Vec k 3) (nb : b ≠ 0) (repr : ∀ y, ∃ s : k, s ≠ 0 ∧ red ∘ x y = s • b)
    (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red F)) ≠ 0) : S.card ≤ 9 := by
  classical
  let ι := algebraMap (𝓞 K) K
  let H := MvPolynomial.map ι F
  have hH : H.IsHomogeneous 3 := hom.map ι
  obtain ⟨a,ha,num,volume⟩ := smoothTernaryCubic_monomialWidths hH smoothK W pos
  let T := ternaryCubicExponents.erase a
  let e : Fin 9 ≃ T := (Fintype.equivFinOfCardEq (show Fintype.card T = 9 by rw [Fintype.card_coe,num])).symm
  let d (l : Fin 9) := (e l).val
  let p (l : Fin 9) : Poly (𝓞 K) 3 := monomial (d l) 1
  let U (l : Fin 9) := monomialWidth W (d l)
  have degree (l) : (d l).degree = 3 := mem_ternaryCubicExponents.mp (Finset.mem_erase.mp (e l).property).2
  have widthSum : (∏ l, U l) ≤ (∏ i, W i)^9 := calc
    _ = ∏ z : T, monomialWidth W z.val := e.prod_comp (fun z : T ↦ monomialWidth W z.val)
    _ = ∏ z ∈ T, monomialWidth W z := Finset.prod_coe_sort T (monomialWidth W)
    _ ≤ _ := volume
  let M : Matrix S (Fin 9) K := of fun y j ↦ ι (eval (x y) (p j))
  have dependent : ¬ LinearIndependent K M.col := by
    intro independent
    obtain ⟨rows,nz⟩ := exists_row_minor M independent
    have detZero := smoothPlaneCurve_det_zero red surj hp F hom (fun i ↦ x (rows i))
      (fun i ↦ on (rows i)) b nb (fun i ↦ repr (rows i)) smooth p
      (fun l ↦ isHomogeneous_monomial 1 (degree l)) U
      (fun l ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (pos i).le _)
      (fun i l ↦ integralMonomial_width W (x (rows i)) (size (rows i)) (d l))
      ((mul_le_mul_of_nonneg_left widthSum (by positivity)).trans_lt budget)
    exact nz ((ι.map_det (of fun i l ↦ eval (x (rows i)) (p l))).symm.trans ((congrArg ι detZero).trans (map_zero ι)))
  obtain ⟨u,hsum,l₀,nonzero⟩ := Fintype.not_linearIndependent_iff.mp dependent
  let G : Poly K 3 := ∑ j, monomial (d j) (u j)
  have injective : Function.Injective d := Subtype.val_injective.comp e.injective
  have coeff (l) : G.coeff (d l) = u l := by
    simp only [G,coeff_sum,coeff_monomial,injective.eq_iff]
    simp
  have nG : G ≠ 0 := fun eq ↦ nonzero (by simpa [eq] using (coeff l₀).symm)
  have omitted : G.coeff a = 0 := by
    simp only [G,coeff_sum,coeff_monomial]
    exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right (Finset.mem_erase.mp (e l).property).1
  have hG : G.IsHomogeneous 3 := (homogeneousSubmodule (Fin 3) K 3).sum_mem fun j _ ↦
    isHomogeneous_monomial _ (degree j)
  have proper : ¬ H ∣ G := fun h ↦ missingCoefficient_not_dvd nG
    (hG.totalDegree_le.trans_eq (hH.totalDegree irr.ne_zero).symm) a (mem_support_iff.mp ha) omitted
    (map_dvd (MvPolynomial.map (algebraMap K (Alg K))) h)
  have transfer (L : Poly K 3) (homL : L.IsHomogeneous 3) (van : ∀ y, eval (ι ∘ x y) L = 0) :
      ∀ y ∈ S, y ∈ hypersurface L := by
    intro y hy
    obtain ⟨t,nt,rep⟩ := lifts ⟨y,hy⟩
    have eq := van ⟨y,hy⟩
    rw [rep,homL.eval_smul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ nt)
  apply projectivePlaneIntersection_card hH irr hG proper S
  · exact transfer H hH fun y ↦ (MvPolynomial.map_eval ι (x y) F).symm.trans ((congrArg ι (on y)).trans (map_zero ι))
  · apply transfer G hG
    intro y
    have entry (j) : M y j = (d j).prod (fun i z ↦ (ι (x y i))^z) := by
      change ι (eval (x y) (monomial (d j) 1)) = _
      rw [MvPolynomial.map_eval,map_monomial,map_one,eval_monomial,one_mul]
      rfl
    simpa only [G,map_sum,eval_monomial,Matrix.col_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Pi.zero_apply,entry,Function.comp_apply] using congrFun hsum y

end DimensionGrowth
